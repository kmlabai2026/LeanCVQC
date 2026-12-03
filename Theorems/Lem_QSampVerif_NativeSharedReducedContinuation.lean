import Theorems.Lem_QSampVerif_NativeSharedReducedEvents

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement IndependentEnsembleHybrid
open scoped Matrix ComplexOrder MatrixOrder Classical

noncomputable section

private theorem pathEffect_posSemidef {n gates reports : ℕ} (records : List (SharedEvalRecord n gates reports)) :
    (sharedEvalPathEffect records).PosSemidef := by
  induction records with
  | nil => exact Matrix.PosSemidef.one
  | cons r rs ih => exact ih.conjTranspose_mul_mul_same r.operator

private theorem quad_one_value {n : ℕ} [DecidableEq (Qubits n)] (ψ : QState n) :
    quad (1 : Matrix (Qubits n) (Qubits n) ℂ) ψ = (bornWeight ψ : ℂ) := by
  simp only [quad,Matrix.one_mulVec,dotProduct,Pi.star_apply,bornWeight,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_sum,Complex.sq_norm]

private theorem quad_trace {n : ℕ} (F : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    (F * Matrix.vecMulVec ψ (star ψ)).trace = quad F ψ := by
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,quad,dotProduct_comm]

private theorem quad_one_sub {n : ℕ} [DecidableEq (Qubits n)] (F : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    quad (1-F) ψ = (bornWeight ψ : ℂ)-quad F ψ := by
  rw [← quad_one_value ψ]
  simp only [quad,Matrix.sub_mulVec,dotProduct_sub]

private theorem runFrom_bool_le_weight (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start count : ℕ) (history : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) start count history ψ ≤ bornWeight ψ := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  rw [runFrom_eq_adaptiveEffect]
  let E := adaptiveEffect P next accept start count history
  have h := (Complex.nonneg_iff.mp ((adaptiveEffect_bounded P next accept start count history).2.dotProduct_mulVec_nonneg ψ)).1
  change 0 ≤ (quad ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)-E) ψ).re at h
  rw [quad_one_sub,Complex.sub_re,Complex.ofReal_re] at h
  exact sub_nonneg.mp h

private theorem exists_compactInput {n m : ℕ} (e : Fin n ↪ Fin m) (u : QState n) :
    ∃ ψ : QState m, referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) = Matrix.vecMulVec u (star u) ∧
      bornWeight ψ = bornWeight u := by
  let chart := wireSubsetBasisEquiv e
  let zero : {i : Fin m // i ∉ Set.range e} → Bool := fun _ => false
  let ψ : QState m := fun x => if (chart x).2 = zero then u (chart x).1 else 0
  have hChart (x : Qubits n) (s : {i : Fin m // i ∉ Set.range e} → Bool) :
      ψ (chart.symm (x,s)) = if s = zero then u x else 0 := by simp [ψ]
  refine ⟨ψ,?_,?_⟩
  · ext x y
    change (∑ s, ψ (chart.symm (x,s))*star (ψ (chart.symm (y,s)))) = u x*star (u y)
    simp_rw [hChart]
    rw [Finset.sum_eq_single zero]
    · simp
    · intro s _ hs
      simp [hs]
    · simp
  · change (∑ x, ‖ψ x‖^2) = _
    rw [← chart.symm.sum_comp (fun x => ‖ψ x‖^2),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [hChart]
    rw [Finset.sum_eq_single zero]
    · simp
    · intro s _ hs
      simp [hs]
    · simp

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
private abbrev work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)

/-- The exact accepted continuation after a fixed preparation history
is one bounded effect on the active computation input. The equivalence
holds for arbitrary incoming entanglement and all literal suffix reports. -/
theorem exists_sharedEvalReducedEffect {n : ℕ} (e : Fin n ↪ Fin P.n)
    (next : Transcript → Str) (accept : Transcript → Bool) (history : Transcript)
    (hCertified : ∀ a : Path (fullProver M P gates reports rounds) P.steps.length rounds,
      let rows := adaptiveRecords (fullProver M P gates reports rounds) next P.steps.length rounds a history
      let last := history++rows.map Prod.snd
      accept last = true → ∀ i : Fin rounds,
        ∃ cmd : SharedEvalCommand P.n gates,
          next (last.take (history.length+i.val)) = evalProgram P.n gates reports cmd.circuit cmd.dataFits ∧ cmd.PlacedOn e)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    ∃ E : Matrix (Qubits n) (Qubits n) ℂ, IndependentEnsembleHybrid.IsEffect E ∧
      ∀ ψ : QState P.n,
        runFrom (party next accept) (fullProver M P gates reports rounds) (some [true]) P.steps.length rounds history
          (appendZeroState ψ (work M P gates reports rounds)) =
          (E * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  let Q := fullProver M P gates reports rounds
  let decide (tr : Transcript) := some [accept tr]
  let last (a : Path Q P.steps.length rounds) := history++(adaptiveRecords Q next P.steps.length rounds a history).map Prod.snd
  have hAccepted (tr : Transcript) : decide tr = some [true] ↔ accept tr = true := by cases h : accept tr <;> simp [decide,h]
  obtain ⟨large,hLarge,hMass⟩ := runFrom_sharedEvalCorePaths_with M P gates reports rounds next decide [true] history
    (fun _ _ cmd => cmd.PlacedOn e) (fun a h => hCertified a ((hAccepted (last a)).mp h)) hDecoder
  have chooseSmall (a : Path Q P.steps.length rounds) : ∃ small : List (SharedEvalRecord n gates reports),
      accept (last a) = true → List.Forall₂ (SharedEvalRecord.Placed e) small ((large a).map Prod.snd) := by
    by_cases h : accept (last a) = true
    · obtain ⟨small,hPlaced⟩ := compactRecords_of_placed e ((large a).map Prod.snd) (by
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        exact (hLarge a ((hAccepted (last a)).mpr h)).2.2 s hs)
      exact ⟨small,fun _ => hPlaced⟩
    · exact ⟨[],fun he => (h he).elim⟩
  choose small hSmall using chooseSmall
  let effect (a : Path Q P.steps.length rounds) := if accept (last a) then sharedEvalPathEffect (small a) else 0
  let E := ∑ a : Path Q P.steps.length rounds, effect a
  have hE (ψ : QState P.n) :
      runFrom (party next accept) Q (some [true]) P.steps.length rounds history
        (appendZeroState ψ (work M P gates reports rounds)) =
        (E * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
    change runFrom (adaptiveParty next decide) Q (some [true]) P.steps.length rounds history
      (appendZeroState ψ (work M P gates reports rounds)) = _
    rw [hMass ψ]
    change _ = ((∑ a, effect a) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re
    rw [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (if decide (last a) = some [true] then bornWeight ((large a).foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ) else 0) = _
    by_cases h : accept (last a) = true
    · rw [if_pos ((hAccepted (last a)).mpr h)]
      simp only [effect,if_pos h,← List.foldl_map]
      exact sharedEvalCoreFold_placed_marginal e _ _ (hSmall a h) ψ
    · rw [if_neg (fun he => h ((hAccepted (last a)).mp he))]
      simp [effect,h]
  have hPos : E.PosSemidef := Matrix.posSemidef_sum _ fun a _ => by
    by_cases h : accept (last a) = true
    · simpa only [effect,if_pos h] using pathEffect_posSemidef (small a)
    · simpa only [effect,if_neg h] using (Matrix.PosSemidef.zero : (0 : Matrix (Qubits n) (Qubits n) ℂ).PosSemidef)
  refine ⟨E,⟨hPos,?_⟩,hE⟩
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hPos.isHermitian)
  intro u
  obtain ⟨ψ,hMarginal,hNorm⟩ := exists_compactInput e u
  have hBound := runFrom_bool_le_weight Q next accept P.steps.length rounds history
    (appendZeroState ψ (work M P gates reports rounds))
  rw [hE,hMarginal,quad_trace] at hBound
  have hBound' : (quad E u).re ≤ bornWeight u :=
    hBound.trans_eq ((appendZeroState_bornWeight ψ (work M P gates reports rounds)).trans hNorm)
  have hImag : (quad E u).im = 0 := (Complex.nonneg_iff.mp (hPos.dotProduct_mulVec_nonneg u)).2.symm
  change 0 ≤ quad ((1 : Matrix (Qubits n) (Qubits n) ℂ)-E) u
  rw [quad_one_sub]
  exact Complex.nonneg_iff.mpr ⟨by simpa only [Complex.sub_re,Complex.ofReal_re] using sub_nonneg.mpr hBound',
    by simp only [Complex.sub_im,Complex.ofReal_im,hImag,sub_zero]⟩

/-- The actual clipped verifier can use the compact effect after any
original preparation and disclosure transcript of the right length. -/
theorem sharedEvalVerifier_continuationEffect {n : ℕ} (e : Fin n ↪ Fin P.n)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (event : Finset Str)
    (history : Transcript) (hHistory : history.length = P.steps.length)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpecWith V lam C P.steps.length P.n gates reports
      (fun tape' _ _ cmd => tape' = tape → cmd.PlacedOn e))
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let accept := fun tr => acceptedEvent (V.output (V.view x tape tr)) event
    ∃ E : Matrix (Qubits n) (Qubits n) ℂ, IndependentEnsembleHybrid.IsEffect E ∧
      ∀ ψ : QState P.n,
        runFrom (party next accept) (fullProver M P gates reports rounds) (some [true]) P.steps.length rounds history
          (appendZeroState ψ (work M P gates reports rounds)) =
          (E * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  intro x next accept
  apply exists_sharedEvalReducedEffect M P gates reports rounds e next accept history _ hDecoder
  intro a rows last hAccept i
  have hLen : last.length = V.rounds x := by
    change (history++rows.map Prod.snd).length = _
    rw [List.length_append,List.length_map,hHistory,show rows.length = rounds from adaptiveRecords_length ..,hRounds]
  have hSome : (V.output (V.view x tape last)).isSome = true := by
    change acceptedEvent (V.output (V.view x tape last)) event = true at hAccept
    cases h : V.output (V.view x tape last) with
    | none => simp [acceptedEvent,h] at hAccept
    | some s => rfl
  have hIn : P.steps.length+i.val < last.length := by
    rw [hLen,hRounds]
    exact Nat.add_lt_add_left i.isLt _
  obtain ⟨cmd,_,hMessage,hPlaced⟩ := hSpec tape last (P.steps.length+i.val) hLen (Nat.le_add_right ..) hIn hSome
  rw [hHistory]
  exact ⟨cmd,hMessage,hPlaced rfl⟩

end

end QSampVerif.NativeEvalProgram
