import Theorems.Lem_QSampVerif_RSPCanonicalIdealPaths
import Theorems.Lem_QSampVerif_RSPRetainedTerminalLaw

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open HNTest.RSPMBQCSharedReplay MBQCSharedRecords
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

theorem CanonicalMBQC.tag_reportLength (copies : List MBQCDimensions) :
    (CanonicalMBQC.tag r copies).outW.length = 8*r^2 := by
  unfold CanonicalMBQC.tag rspTagRoutedStep
  exact rspTagNativeStep_report_length r _

/-- The protected label log used by the retained effect gives back the
same complete axis and result banks as the ideal ensemble. -/
theorem retainedTagLog_banks (axes : Fin (r*r) → Fin 9 → Axis) (bits : Fin (r*r) → Qubits 9) :
    let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
    let hKeep := tagLabelLog_keep axes (fun i => List.ofFn (bits i))
    RetainedContinuation.axes log hKeep = axes ∧ RetainedContinuation.labels log hKeep = bits := by
  intro log hKeep
  constructor
  · funext i
    unfold RetainedContinuation.axes
    rw [tagLabelLog_entry,Equiv.apply_symm_apply]
  · funext i j
    unfold RetainedContinuation.labels
    rw [tagLabelLog_entry,Equiv.apply_symm_apply]
    change (List.ofFn (bits i)).getD j.val false = bits i j
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos j.isLt]
    rfl

/-- The keyed Bell output is the per-wire input of the original compact
copy programs, including their fresh scratch. -/
theorem retainedTagLog_compactInput (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (keyTape : Str) (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Str)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice) :
    let P := compactMBQCProver (dimensions plans)
    let m := mbqcPlanVertices plans
    let log := rspTagLabelLog r axes labels
    let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
    initial = TrapCopy.wireProduct (inputKet (n := P.n) plans (rspMBQCKeyList log m keyTape)) ∧
      bornWeight initial = 1 := by
  intro P m log initial
  let hKeep := tagLabelLog_keep axes labels
  have hMode : ∀ i : Fin m, ∃ choice : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
        ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice := by
    intro i
    rw [tagLabelLog_entry]
    simpa only [Equiv.apply_symm_apply] using hModes i
  exact ⟨appendZeroState_inputKet log plans hKeep hM keyTape (m*7) hMode,
    (appendZeroState_bornWeight _ _).trans (rspMBQCPaddedInput_bornWeight log hKeep hM keyTape)⟩

/-- The physical compact path has exactly the received records of the
replayed copy jobs at the original terminal clock. -/
theorem retainedNext_compact_fullRecords (plans : List MBQCCopyPlan) (keys : List MBQCPadWord.Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    ∀ a : Path P 0 P.steps.length,
      let actual := adaptiveRecords P (retainedNext plans keys mask V x) 0 P.steps.length a []
      actual = placedRecords bank (jobs copies (replay plans 0 keys mask V x (actual.map Prod.snd))) := by
  intro copies m P bank
  let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
  have hCount : P.steps.length = k := retainedNext_compact_clock plans V x hCols
  have hReplay (rounds : ℕ) (hRound : rounds = k) (a : Path P 0 rounds) :
      let actual := adaptiveRecords P (retainedNext plans keys mask V x) 0 rounds a []
      actual = placedRecords bank (jobs copies (replay plans 0 keys mask V x (actual.map Prod.snd))) := by
    subst rounds
    exact retainedNext_compact_records plans keys mask V x hCap hCols a
  exact hReplay P.steps.length hCount

/-- The ideal retained computation can be checked wholly on the compact
MBQC paths. They use the original raw copy reports and their original
terminal keys, starting from the ideal product prepared by the Bell round. -/
theorem retainedController_ideal_compactTerminal (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (axes : Fin (r*r) → Fin 9 → Axis)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice)
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript →
      Matrix (Qubits (compactMBQCProver (dimensions plans)).n) (Qubits (compactMBQCProver (dimensions plans)).n) ℂ)
    (probability : ℝ) :
    let copies := dimensions plans
    let P := compactMBQCProver copies
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let e (i : Fin (r*r)) := idealPreparationEnsemble (axes i)
    (∀ (bits : Fin (r*r) → Qubits 9) (raw : Str),
      let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
      let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
      let initial := appendZeroState (rspMBQCPaddedInput log (mbqcPlanVertices plans) keyTape) (mbqcPlanVertices plans*7)
      ∀ a : Path P 0 P.steps.length,
        let branch := adaptivePath P (retainedNext plans keys maskTape V x) 0 P.steps.length a [] initial
        raw.length = (CanonicalMBQC.tag r copies).outW.length →
        rspTagReplyAccepted r log raw = true →
        validateCopies plans 0 keys maskTape V x branch.1 = true →
        (finish axes bits (([],raw)::branch.1) * Matrix.vecMulVec branch.2 (star branch.2)).trace.re =
          probability * bornWeight branch.2) →
    (Ensemble.sequence (r*r) e).evaluate
      (rspRetainedTest (T.effectWithFinal (CanonicalMBQC.compactPlacement copies hM) finish) axes) = probability := by
  intro copies P T e hCompact
  apply retainedController_ideal_terminal plans hM V x keyTape maskTape hCap hCols axes hModes
    (CanonicalMBQC.compactPlacement copies hM) finish probability
  intro bits log ψ a hKeep w b branch hAccept
  let normalized := ∏ v : RSPTagVertex r, (Real.sqrt (((2 : ℝ)^9)⁻¹) : ℂ)
  let ideal : QState (r*r*9) := fun u => (∏ v : RSPTagVertex r, sourceBankAmplitude (axes (rspTagVertexOrder r v))
    (bits (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))) * normalized
  have hIdeal : ψ = ideal := by
    funext u
    simp only [ψ,ideal,idealPreparationEnsemble_vec,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,normalized]
    exact mul_comm _ _
  have hCount : T.steps.length = P.steps.length+1 := CanonicalMBQC.steps_length copies hM
  let send := T.next w b
  have hNil : send [] = [] := rfl
  obtain ⟨index,hIndex⟩ := CanonicalMBQC.idealPaths_compactMarginal copies hM axes bits normalized keyTape send hNil P.steps.length
  have hPath : ∃ (bell : Qubits (CanonicalMBQC.tag r copies).outW.length) (q : Path P 0 P.steps.length),
      let raw := List.ofFn bell
      let first := CanonicalMBQC.tag r copies
      let weight := bornWeight (rawResponse (some first) [] raw
        (appendZeroState ideal (CanonicalMBQC.work r copies)))
      let initial := appendZeroState (rspMBQCPaddedInput log (mbqcPlanVertices plans) keyTape) (mbqcPlanVertices plans*7)
      let result := adaptivePath P send 0 P.steps.length q [([],raw)] initial
      branch.1 = result.1 ∧
        referenceMarginal (CanonicalMBQC.compactPlacement copies hM) (Matrix.vecMulVec branch.2 (star branch.2)) =
          (weight : ℂ) • Matrix.vecMulVec result.2 (star result.2) ∧
        bornWeight branch.2 = weight * bornWeight result.2 := by
    let full : Prover := ⟨CanonicalMBQC.width r copies,T.steps⟩
    have transport (clock : ℕ) (hc : clock = P.steps.length+1) (p : Path full 0 clock) :
        let actual := adaptivePath full send 0 clock p [] (appendZeroState ideal (CanonicalMBQC.work r copies))
        ∃ (bell : Qubits (CanonicalMBQC.tag r copies).outW.length) (q : Path P 0 P.steps.length),
          let raw := List.ofFn bell
          let weight := bornWeight (rawResponse (some (CanonicalMBQC.tag r copies)) [] raw
            (appendZeroState ideal (CanonicalMBQC.work r copies)))
          let initial := appendZeroState (rspMBQCPaddedInput log (mbqcPlanVertices plans) keyTape) (mbqcPlanVertices plans*7)
          let result := adaptivePath P send 0 P.steps.length q [([],raw)] initial
          actual.1 = result.1 ∧
            referenceMarginal (CanonicalMBQC.compactPlacement copies hM) (Matrix.vecMulVec actual.2 (star actual.2)) =
              (weight : ℂ) • Matrix.vecMulVec result.2 (star result.2) ∧
            bornWeight actual.2 = weight * bornWeight result.2 := by
      subst clock
      obtain ⟨⟨bell,q⟩,rfl⟩ := index.surjective p
      exact ⟨bell,q,hIndex bell q⟩
    dsimp only [branch]
    rw [hIdeal]
    exact transport T.steps.length hCount a
  obtain ⟨bell,q,hTrace,hDensity,hWeight⟩ := hPath
  let raw := List.ofFn bell
  let initial := appendZeroState (rspMBQCPaddedInput log (mbqcPlanVertices plans) keyTape) (mbqcPlanVertices plans*7)
  let next := retainedNext plans (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x
  obtain ⟨tail,φ,_,hFrom,hTo⟩ := adaptivePath_sharedSuffix P send next 0 P.steps.length [([],raw)] [] q initial
    (fun tail _ => retainedNext_afterBell plans hM V x keyTape maskTape log hKeep raw tail)
  rw [hFrom] at hTrace hDensity hWeight
  change T.accept w b branch.1 = true at hAccept
  rw [hTrace,List.singleton_append,retainedAccept_afterBell plans hM V x keyTape maskTape log hKeep raw tail,
    Bool.and_eq_true] at hAccept
  have hChecked : validateCopies plans 0 (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x
      (adaptivePath P next 0 P.steps.length q [] initial).1 = true := by
    rw [hTo,List.nil_append]
    exact hAccept.2
  have hResult :
      (finish w b (([],raw)::(adaptivePath P next 0 P.steps.length q [] initial).1) *
        Matrix.vecMulVec (adaptivePath P next 0 P.steps.length q [] initial).2
          (star (adaptivePath P next 0 P.steps.length q [] initial).2)).trace.re =
        probability * bornWeight (adaptivePath P next 0 P.steps.length q [] initial).2 :=
    by
      obtain ⟨hAxes,hBits⟩ := retainedTagLog_banks axes bits
      change w = axes at hAxes
      change b = bits at hBits
      rw [hAxes,hBits]
      exact hCompact bits raw q List.length_ofFn hAccept.1 hChecked
  rw [hTo,List.nil_append] at hResult
  change
    (finish w b branch.1 * referenceMarginal (CanonicalMBQC.compactPlacement copies hM)
      (Matrix.vecMulVec branch.2 (star branch.2))).trace.re = probability * bornWeight branch.2
  rw [hTrace,hDensity,hWeight,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  simp only [List.singleton_append] at hResult ⊢
  rw [hResult]
  ring

end

end QSampVerif.HNTest.NativeMeasurement
