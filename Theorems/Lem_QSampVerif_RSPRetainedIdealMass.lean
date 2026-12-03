import Theorems.Lem_QSampVerif_RSPRetainedIdealController
import Theorems.Lem_QSampVerif_RSPPhysicalFrontContinuation

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval MBQCPadWord
open NativeRoundSerializer IndependentEnsembleHybrid
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
private theorem tagLabelLog_banks (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Str) :
    let log := rspTagLabelLog r axes labels
    (∀ p ∈ log.retained, p.attempt < log.attempts) ∧ (log.retained.map RSPRetainedPreparation.attempt).Nodup := by
  intro log
  constructor
  · simp only [log,rspTagLabelLog,List.mem_reverse,List.mem_map]
    rintro p ⟨i,_,rfl⟩
    exact i.isLt
  · simp only [log,rspTagLabelLog,List.map_reverse,List.nodup_reverse,List.map_map]
    exact (List.nodup_finRange _).map Fin.val_injective

private theorem ofFn_getD {n : ℕ} (b : Qubits n) (i : Fin n) : (List.ofFn b).getD i.val false = b i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

private theorem runFrom_remap_equiv (P : Prover) {n : ℕ} (e : Fin P.n ≃ Fin n)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState n) :
    runFrom (party next accept) (remapProver P e.toEmbedding) (some [true]) i k tr ψ =
      runFrom (party next accept) P (some [true]) i k tr (fun y => ψ (y ∘ e.symm)) := by
  let split := wireSubsetBasisEquiv e.toEmbedding
  let Out := {j : Fin n // j ∉ Set.range e.toEmbedding}
  let _ : IsEmpty Out := ⟨fun j => j.property (e.surjective j.val)⟩
  let s : Out → Bool := fun _ => false
  have hFiber (u : Qubits P.n) : split.symm (u,s) = u ∘ e.symm := by
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    have h := congrArg Prod.fst (split.apply_symm_apply (u,s))
    change (split.symm (u,s)) ∘ e = u at h
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun h j
  have h := runFrom_remapProver P e.toEmbedding next accept i k tr ψ
  change _ = ∑ z : Out → Bool, runFrom (party next accept) P (some [true]) i k tr (fun u => ψ (split.symm (u,z))) at h
  rw [h,Finset.sum_eq_single s]
  · have hφ : (fun u => ψ (split.symm (u,s))) = fun y => ψ (y ∘ e.symm) := by
      funext u
      rw [hFiber]
    rw [hφ]
  · intro j _ hj
    exact (hj (Subsingleton.elim _ _)).elim
  · exact fun h => (h (Finset.mem_univ s)).elim

/-- An ideal chronological retained product passes the complete canonical
Bell and MBQC experiment, provided its source axes have the announced
copy modes. The scalar covers both normalized and weighted ideal branches. -/
theorem retainedController_ideal_product (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9) (scale : ℂ)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice) :
    let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let ψ : QState (r*r*9) := fun u => (∏ v : RSPTagVertex r, sourceBankAmplitude (axes (rspTagVertexOrder r v))
      (labels (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))) * scale
    (quad (T.effect log) ψ).re = bornWeight ψ := by
  intro log T ψ
  let copies := dimensions plans
  let m := mbqcPlanVertices plans
  let n := r*r*9+r*r
  let scratch := m*7
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let equiv : Fin (CanonicalMBQC.width r copies) ≃ Fin (n+scratch) := finCongr (Nat.add_assoc _ _ _).symm
  let E := equiv.toEmbedding
  let words := fun i => List.ofFn (labels i)
  let hKeep : r*r ≤ log.retained.length := tagLabelLog_keep axes words
  let b := tagLabelLog_banks axes words
  let keep := rspTagChosenAttempts r log hKeep b.1 b.2
  let bank : (Fin log.attempts × Fin 9) ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right _ _))
  let output : RSPTagVertex r ↪ Fin n := (rspTagVertexOrder r).toEmbedding.trans (wireOffset (r*r*9) le_rfl)
  have hApart (i : Fin log.attempts × Fin 9) (v : RSPTagVertex r) : bank i ≠ output v := by
    intro h
    have hn := congrArg Fin.val h
    have hi : (finProdFinEquiv i).val < r*r*9 := (finProdFinEquiv i).isLt
    change (finProdFinEquiv i).val = r*r*9 + (rspTagVertexOrder r v).val at hn
    omega
  have hKeepIndex (v : RSPTagVertex r) : keep v = rspTagVertexOrder r v := by
    apply Fin.ext
    change (keptAtTagVertex r log hKeep v).attempt = (rspTagVertexOrder r v).val
    rw [tagLabelLog_entry]
  let unused : QState n := fun y => scale * zeroState (r*r) (y ∘ Fin.natAdd (r*r*9))
  have hUnused (y : Qubits n) (v : RSPTagVertex r) (j : Fin 9) (c : Bool) :
      unused (Function.update y (bank (keep v,j)) c) = unused y := by
    have hOff (t : Fin (r*r)) : Fin.natAdd (r*r*9) t ≠ bank (keep v,j) := by
      intro h
      have hv := congrArg Fin.val h
      have hb : (finProdFinEquiv (keep v,j)).val < r*r*9 := (finProdFinEquiv (keep v,j)).isLt
      change r*r*9+t.val = (finProdFinEquiv (keep v,j)).val at hv
      omega
    have he : Function.update y (bank (keep v,j)) c ∘ Fin.natAdd (r*r*9) = y ∘ Fin.natAdd (r*r*9) := by
      funext t
      exact Function.update_of_ne (hOff t) c y
    unfold unused
    rw [he]
  let input := chronologicalBankInput r log hKeep b.1 b.2 bank unused
  have hInput : input = appendZeroState ψ (r*r) := by
    funext y
    have hBank (v : RSPTagVertex r) (j : Fin 9) : bank (keep v,j) = Fin.castAdd (r*r) (rspTagReferenceOrder r (v,j)) := by
      rw [hKeepIndex]
      rfl
    change (∏ v : RSPTagVertex r, sourceBankAmplitude (keptAtTagVertex r log hKeep v).axes (keptAtTagVertex r log hKeep v).label
      (fun j => y (bank (keep v,j)))) * unused y = ψ (y ∘ Fin.castAdd (r*r)) * zeroState (r*r) (y ∘ Fin.natAdd (r*r*9))
    simp only [hBank,unused,ψ,Function.comp_apply,mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [show keptAtTagVertex r log hKeep v = _ from tagLabelLog_entry axes words v]
    simp only [words,ofFn_getD]
  let low := rspTagRoutedStep bank keep output hApart
  let canon := CanonicalMBQC.tag r copies
  let high := remapStep E canon
  have hHigh : remapStep lift low = high := by
    unfold low high canon CanonicalMBQC.tag
    rw [rspTagRoutedStep_remap,rspTagRoutedStep_remap]
    have hOutput : output.trans lift = (CanonicalMBQC.output r copies).trans E := by
      apply Function.Embedding.ext
      intro v
      apply Fin.ext
      rfl
    have hRef (v : RSPTagVertex r) (j : Fin 9) : (bank.trans lift) (keep v,j) =
        ((CanonicalMBQC.original r copies).trans E) (rspTagVertexOrder r v,j) := by
      rw [hKeepIndex]
      apply Fin.ext
      rfl
    exact rspTagRoutedStep_congrSelected _ _ _ _ _ _ hOutput _ _ hRef
  let send := T.next (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)
  let flag := T.accept (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)
  let P := remapProver ⟨CanonicalMBQC.width r copies,T.steps⟩ E
  let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
  have hData : r*r*9+mbqcVertexCount copies ≤ n := Nat.add_le_add_left hM _
  let steps := placedMBQCSteps (n := n+scratch) (r*r*9) n copies hData (Nat.le_refl _)
  have hSteps : P.steps = high :: (steps.1 ++ steps.2) := by
    have hApart (a : Fin (r*r) × Fin 9) (v : RSPTagVertex r) :
        ((CanonicalMBQC.original r copies).trans E) a ≠ ((CanonicalMBQC.output r copies).trans E) v := by
      intro hv
      have hx := congrArg Fin.val hv
      have ha := (finProdFinEquiv a).isLt
      change (finProdFinEquiv a).val = r*r*9+(rspTagVertexOrder r v).val at hx
      omega
    have hWork : n+mbqcVertexCount copies*7 ≤ CanonicalMBQC.width r copies := by
      dsimp only [n,CanonicalMBQC.width,CanonicalMBQC.work]
      omega
    have hSplit : (mbqcSplitPlacement (n := CanonicalMBQC.width r copies) (mbqcVertexCount copies)
        (r*r*9) n hData hWork).trans E =
        mbqcSplitPlacement (n := n+scratch) (mbqcVertexCount copies) (r*r*9) n hData le_rfl := by
      apply Function.Embedding.ext
      intro j
      apply Fin.ext
      change (mbqcSplitPlacement (n := CanonicalMBQC.width r copies) (mbqcVertexCount copies)
        (r*r*9) n hData hWork j).val = (mbqcSplitPlacement _ _ _ hData le_rfl j).val
      rw [mbqcSplitPlacement_val,mbqcSplitPlacement_val]
    have hh := canonicalMBQC_steps_remap copies hM E (r*r*9) n hData le_rfl hApart hSplit
    dsimp only at hh
    refine hh.trans (congrArg (· :: (steps.1 ++ steps.2)) ?_)
    exact (rspTagRoutedStep_remap E _ _ _ _).symm
  have hTail : (steps.1 ++ steps.2).length = k := by
    have h := placedMBQCSteps_length (n := n+scratch) (r*r*9) n copies hData le_rfl
    change steps.1.length = _ ∧ steps.2.length = _ at h
    rw [List.length_append,h.1,h.2]
    congr 1
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map]
    · intro j hj _
      have hi : j < copies.length := by simpa only [List.length_map] using hj
      have hPos : 0 < (copies[j]'hi).2 := hCols ⟨j,hi⟩
      simp only [List.getElem_map,MBQCDimensions.terminalRounds,if_pos hPos]
  have hTotal : T.steps.length = k+1 := by
    have hp : P.steps.length = T.steps.length := List.length_map ..
    rw [← hp,hSteps,List.length_cons,hTail]
  have hInit : (fun y => appendZeroState input scratch (y ∘ equiv.symm)) =
      appendZeroState ψ (CanonicalMBQC.work r copies) := by
    funext y
    rw [hInput]
    change (ψ ((y ∘ equiv.symm ∘ Fin.castAdd scratch) ∘ Fin.castAdd (r*r)) *
        zeroState (r*r) ((y ∘ equiv.symm ∘ Fin.castAdd scratch) ∘ Fin.natAdd (r*r*9))) *
      zeroState scratch ((y ∘ equiv.symm) ∘ Fin.natAdd n) = _
    have hLeft : (y ∘ equiv.symm ∘ Fin.castAdd scratch) ∘ Fin.castAdd (r*r) = y ∘ Fin.castAdd (r*r+scratch) := by
      funext j
      apply congrArg y
      apply Fin.ext
      rfl
    have hMiddle : (y ∘ equiv.symm ∘ Fin.castAdd scratch) ∘ Fin.natAdd (r*r*9) =
        (y ∘ Fin.natAdd (r*r*9)) ∘ Fin.castAdd scratch := by
      funext j
      apply congrArg y
      apply Fin.ext
      rfl
    have hRight : (y ∘ equiv.symm) ∘ Fin.natAdd n = (y ∘ Fin.natAdd (r*r*9)) ∘ Fin.natAdd (r*r) := by
      funext j
      apply congrArg y
      apply Fin.ext
      change (r*r*9+r*r)+j.val = r*r*9+(r*r+j.val)
      rw [Nat.add_assoc]
    rw [hLeft,hMiddle,hRight,mul_assoc]
    change ψ (y ∘ Fin.castAdd (r*r+scratch)) * appendZeroState (zeroState (r*r)) scratch (y ∘ Fin.natAdd (r*r*9)) = _
    rw [appendZeroState_zeroState]
    rfl
  have hMode : ∀ i : Fin m, ∃ c : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
        ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis c := by
    intro i
    rw [tagLabelLog_entry]
    simp only [Equiv.apply_symm_apply]
    exact hModes i
  let compact := compactMBQCProver copies
  let initial : QState compact.n := appendZeroState (rspMBQCPaddedInput log m keyTape) scratch
  have hInitial : initial = TrapCopy.wireProduct (inputKet (n := compact.n) plans (rspMBQCKeyList log m keyTape)) :=
    appendZeroState_inputKet log plans hKeep hM keyTape scratch hMode
  have hNorm : bornWeight initial = 1 := (appendZeroState_bornWeight _ _).trans (rspMBQCPaddedInput_bornWeight log hKeep hM keyTape)
  have hCompact (raw : Str) : runFrom (party send flag) compact (some [true]) 0 k [([],raw)] initial =
      if rspTagReplyAccepted r log raw then 1 else 0 := by
    rw [runFrom_eq_adaptiveEffect]
    have h := retainedController_effect_afterBell plans hM V x keyTape maskTape log hKeep raw k
    change adaptiveEffect compact send flag 0 k [([],raw)] = _ at h
    rw [h]
    by_cases hRaw : rspTagReplyAccepted r log raw = true
    · rw [if_pos hRaw,if_pos hRaw,← runFrom_eq_adaptiveEffect,hInitial]
      have hAccept := retainedNext_compact_acceptMass plans (rspMBQCKeyList log m keyTape) maskTape V x hCap hCols
      exact hAccept.trans ((congrArg bornWeight hInitial).symm.trans hNorm)
    · rw [if_neg hRaw,if_neg hRaw]
      simp [quad]
  have hBranch (raw : Str) : runFrom (party send flag) P (some [true]) 1 k [([],raw)]
      (rawResponse (some high) [] raw (appendZeroState input scratch)) =
        if rspTagReplyAccepted r log raw then bornWeight (rawResponse (some low) [] raw input) else 0 := by
    have hProj : rawResponse (some high) [] raw (appendZeroState input scratch) =
        appendZeroState (rawResponse (some low) [] raw input) scratch := by
      rw [← hHigh]
      exact rawResponse_appendZero scratch low [] raw input
    have h := rspIdealRoutedReply_MBQCContinuation log hKeep b.1 b.2 bank output hApart (r*r*9)
      (fun _ => rfl) unused hUnused raw keyTape copies hM (Nat.add_le_add_left hM _) [high] send flag k [([],raw)]
    let projected := rawResponse (some low) [] raw input
    change runFrom (party send flag) P (some [true]) 1 k [([],raw)] _ = _
    rw [hProj]
    have hLoad : loadX [] (padEnc []) input = input := by
      unfold loadX
      have hm (i : Fin n) : xmask [] (padEnc []) i = false := rfl
      simp only [hm,Bool.xor_false]
    have hp : projected = (fun y => if low.outW.map y = raw then runLayered low.circ input y else 0) := by
      change (fun y => if low.outW.map y = raw then runLayered low.circ (loadX [] (padEnc []) input) y else 0) = _
      rw [hLoad]
    change runFrom (party send flag) ⟨n+scratch,P.steps⟩ (some [true]) 1 k [([],raw)] (appendZeroState projected scratch) = _
    rw [hSteps]
    rw [hp]
    refine h.trans ?_
    rw [← hp]
    change bornWeight projected * runFrom (party send flag) compact (some [true]) 0 k [([],raw)] initial = _
    rw [hCompact]
    split <;> simp [projected]
  have hEff := T.effect_run log hKeep ψ
  change (quad (T.effect log) ψ).re = runFrom (party send flag) ⟨CanonicalMBQC.width r copies,T.steps⟩
    (some [true]) 0 T.steps.length [] (appendZeroState ψ (CanonicalMBQC.work r copies)) at hEff
  have hh := runFrom_remap_equiv ⟨CanonicalMBQC.width r copies,T.steps⟩ equiv send flag 0 T.steps.length [] (appendZeroState input scratch)
  rw [hInit] at hh
  rw [hEff,← hh,hTotal,runFrom_some_rawReports P send flag 0 k [] (appendZeroState input scratch) high (by rw [hSteps]; rfl)]
  have hSend : send [] = [] := rfl
  simp only [hSend,Nat.zero_add,List.nil_append,hBranch]
  let lifted := outcomeRemap lift low
  have hWord (a : Qubits low.outW.length) : List.ofFn (lifted a) = List.ofFn a := outcomeRemap_word lift low a
  rw [← hHigh]
  let term (a : Qubits (remapStep lift low).outW.length) :=
    if rspTagReplyAccepted r log (List.ofFn a) then bornWeight (rawResponse (some low) [] (List.ofFn a) input) else 0
  change (∑ a, term a) = _
  rw [← lifted.sum_comp term]
  have hTerm (a : Qubits low.outW.length) : term (lifted a) =
      if rspTagReplyAccepted r log (List.ofFn a) then bornWeight (response (some low) [] input a) else 0 := by
    unfold term
    rw [hWord]
    exact if_congr Iff.rfl (congrArg bornWeight (rawResponse_reply (some low) [] a input)) rfl
  simp only [hTerm]
  change (∑ a : Qubits low.outW.length, if rspTagReplyAccepted r log (List.ofFn a) then
    bornWeight (project low.outW a (runLayered low.circ (loadX low.inW (padEnc []) input))) else 0) = _
  rw [← nativeRoundEffect_evaluate low [] (rspTagReplyAccepted r log) input]
  rw [rspTagRoutedStep_effect]
  let ports := rspTagIncidenceWire r bank keep
  let tag := rspTagNativeStep r ports
  have hAccepted (a : Qubits tag.outW.length) :
      rspTagReplyAccepted r log (List.ofFn a) = false → response (some tag) [] input a = 0 := by
    intro hBad
    have hLoad : loadX [] (padEnc []) input = input := by
      unfold loadX
      have hm (i : Fin n) : xmask [] (padEnc []) i = false := rfl
      simp only [hm,Bool.xor_false]
    funext y
    rw [← rawResponse_reply (some tag) [] a input]
    change (if tag.outW.map y = List.ofFn a then runLayered tag.circ (loadX [] (padEnc []) input) y else 0) = _
    rw [hLoad]
    split
    · rename_i hy
      by_contra hn
      have hh := chronologicalTagReport_accepted r log hKeep b.1 b.2 bank unused hUnused y hn
      change rspTagReplyAccepted r log (tag.outW.map y) = true at hh
      rw [hy,hBad] at hh
      exact Bool.noConfusion hh
    · rfl
  rw [nativeRoundEffect_evaluate]
  trans ∑ a : Qubits tag.outW.length, bornWeight (response (some tag) [] input a)
  · apply Finset.sum_congr rfl
    intro a _
    cases he : rspTagReplyAccepted r log (List.ofFn a)
    · have hResult : bornWeight (response (some tag) [] input a) = 0 := by
        rw [hAccepted a he]
        simp [bornWeight]
      simp only [Bool.false_eq_true,if_false,hResult]
    · rfl
  · change ∑ a : Qubits tag.outW.length, bornWeight (project tag.outW a (runLayered tag.circ (loadX tag.inW (padEnc []) input))) = _
    rw [bornWeight_sum_project]
    exact (runLayered_preserves_born_weight _ _).trans ((bornWeight_loadX _ _ _).trans
      ((congrArg bornWeight hInput).trans (appendZeroState_bornWeight _ _)))

/-- The entire retained native preparation suffix accepts the ideal
labeled nine-qubit ensemble with probability one. -/
theorem retainedController_ideal (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (axes : Fin (r*r) → Fin 9 → Axis)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    (Ensemble.sequence (r*r) (fun i => idealPreparationEnsemble (axes i))).evaluate (rspRetainedTest T.effect axes) = 1 := by
  intro T
  let e (i : Fin (r*r)) := idealPreparationEnsemble (axes i)
  let ensemble := Ensemble.sequence (r*r) e
  let One (_ : RSPAttemptLog) : Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ := 1
  have hOne : rspRetainedTest One axes = fun _ => 1 := by
    funext word
    ext a b
    simp [rspRetainedTest,One,Matrix.one_apply,Matrix.submatrix_apply,(rspTagPowerBasis r).injective.eq_iff]
  have hMass : ensemble.mass = 1 := sequence_mass _ _ (fun i => idealPreparationEnsemble_mass (axes i))
  change ensemble.evaluate (rspRetainedTest T.effect axes) = _
  calc
    _ = ensemble.evaluate (rspRetainedTest One axes) := by
      unfold ensemble
      rw [rspRetainedTest_evaluate,rspRetainedTest_evaluate]
      apply Finset.sum_congr rfl
      intro labels _
      let ψ (u : Qubits (r*r*9)) := ∏ v : RSPTagVertex r,
        (e (rspTagVertexOrder r v)).vec (labels (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))
      let c : ℂ := Real.sqrt (((2 : ℝ)^9)⁻¹)
      let scale := c^(r*r)
      have hVec : ψ = fun u => (∏ v : RSPTagVertex r, sourceBankAmplitude (axes (rspTagVertexOrder r v))
          (labels (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))) * scale := by
        funext u
        unfold ψ e
        simp only [idealPreparationEnsemble_vec,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
        rw [mul_comm,Finset.prod_const,Finset.card_univ,Fintype.card_congr (rspTagVertexOrder r),Fintype.card_fin]
      let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
      change (quad (T.effect log) ψ).re = (quad 1 ψ).re
      have hWeight : (quad 1 ψ).re = bornWeight ψ := by
        simp only [quad,Matrix.one_mulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight,
          Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
      rw [hWeight,hVec]
      exact retainedController_ideal_product plans hM V x keyTape maskTape hCap hCols axes labels scale hModes
    _ = 1 := by rw [hOne,Ensemble.evaluate_one,hMass,Complex.one_re]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
