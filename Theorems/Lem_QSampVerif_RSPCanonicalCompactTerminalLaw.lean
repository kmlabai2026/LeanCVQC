import Theorems.Lem_QSampVerif_RSPCanonicalIdealPaths
import Theorems.Lem_QSampVerif_RSPRetainedTerminalLaw

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open HNTest.RSPMBQCSharedReplay
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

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
      let hKeep := tagLabelLog_keep axes (fun i => List.ofFn (bits i))
      let w := RetainedContinuation.axes log hKeep
      let b := RetainedContinuation.labels log hKeep
      let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
      let initial := appendZeroState (rspMBQCPaddedInput log (mbqcPlanVertices plans) keyTape) (mbqcPlanVertices plans*7)
      ∀ a : Path P 0 P.steps.length,
        let branch := adaptivePath P (retainedNext plans keys maskTape V x) 0 P.steps.length a [] initial
        rspTagReplyAccepted r log raw = true →
        validateCopies plans 0 keys maskTape V x branch.1 = true →
        (finish w b (([],raw)::branch.1) * Matrix.vecMulVec branch.2 (star branch.2)).trace.re =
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
    hCompact bits raw q hAccept.1 hChecked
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
