import Theorems.Lem_QSampVerif_RSPRetainedPostEffect
import Theorems.Lem_QSampVerif_RSPRetainedIdealMass

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open HNTest.RSPMBQCSharedReplay
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

/-- A terminal event with fixed conditional probability on each accepted
preparation branch multiplies the original accepted preparation mass. -/
theorem RetainedContinuation.effectWithFinal_mul_acceptedMass {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length) (ψ : QState (r*r*9)) (probability : ℝ)
    (hValue : let axes := RetainedContinuation.axes log hKeep
      let labels := RetainedContinuation.labels log hKeep
      let P : Prover := ⟨r*r*9+q,T.steps⟩
      ∀ a : Path P 0 T.steps.length,
        let branch := adaptivePath P (T.next axes labels) 0 T.steps.length a T.startTranscript (appendZeroState ψ q)
        T.accept axes labels branch.1 = true →
          (finish axes labels branch.1 * referenceMarginal active (Matrix.vecMulVec branch.2 (star branch.2))).trace.re =
            probability * bornWeight branch.2) :
    (quad (T.effectWithFinal active finish log) ψ).re = probability * (quad (T.effect log) ψ).re := by
  let axes := RetainedContinuation.axes log hKeep
  let labels := RetainedContinuation.labels log hKeep
  let P : Prover := ⟨r*r*9+q,T.steps⟩
  let next := T.next axes labels
  let accept := T.accept axes labels
  let output (tr : Transcript) := some [accept tr]
  rw [T.effectWithFinal_quad active finish log hKeep,T.effect_run log hKeep]
  change _ = probability * runFrom (adaptiveParty next output) P (some [true]) 0 T.steps.length T.startTranscript (appendZeroState ψ q)
  rw [runFrom_eq_adaptivePaths,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let branch := adaptivePath P next 0 T.steps.length a T.startTranscript (appendZeroState ψ q)
  have hOut : output branch.1 = some [true] ↔ accept branch.1 = true := by simp [output]
  change (if accept branch.1 then _ else 0) = probability * (if output branch.1 = some [true] then _ else 0)
  rw [if_congr hOut rfl rfl]
  split_ifs with h
  · exact hValue a h
  · rw [mul_zero]

/-- The ideal retained preparation has unit accepted mass. A fixed
conditional output law on its accepting branches is therefore its full
output law, retaining the source's original private labels in the test. -/
theorem retainedController_ideal_terminal (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (axes : Fin (r*r) → Fin 9 → Axis)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice)
    {m : ℕ} (active : Fin m ↪ Fin (CanonicalMBQC.width r (dimensions plans)))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (probability : ℝ) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let e (i : Fin (r*r)) := idealPreparationEnsemble (axes i)
    (∀ bits : Fin (r*r) → Qubits 9,
      let log := rspTagLabelLog r axes (fun i => (e i).label (bits i))
      let ψ : QState (r*r*9) := fun u => ∏ v : RSPTagVertex r,
        (e (rspTagVertexOrder r v)).vec (bits (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))
      ∀ a : Path ⟨CanonicalMBQC.width r (dimensions plans),T.steps⟩ 0 T.steps.length,
        let hKeep := tagLabelLog_keep axes (fun i => (e i).label (bits i))
        let w := RetainedContinuation.axes log hKeep
        let b := RetainedContinuation.labels log hKeep
        let branch := adaptivePath ⟨CanonicalMBQC.width r (dimensions plans),T.steps⟩ (T.next w b) 0 T.steps.length
          a T.startTranscript (appendZeroState ψ (CanonicalMBQC.work r (dimensions plans)))
        T.accept w b branch.1 = true →
          (finish w b branch.1 * referenceMarginal active (Matrix.vecMulVec branch.2 (star branch.2))).trace.re =
            probability * bornWeight branch.2) →
    (Ensemble.sequence (r*r) e).evaluate (rspRetainedTest (T.effectWithFinal active finish) axes) = probability := by
  intro T e hValue
  have hBase : (Ensemble.sequence (r*r) e).evaluate (rspRetainedTest T.effect axes) = 1 :=
    retainedController_ideal plans hM V x keyTape maskTape hCap hCols axes hModes
  calc
    _ = probability * (Ensemble.sequence (r*r) e).evaluate (rspRetainedTest T.effect axes) := by
      rw [rspRetainedTest_evaluate,rspRetainedTest_evaluate,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro bits _
      exact T.effectWithFinal_mul_acceptedMass active finish _ (tagLabelLog_keep axes _) _ probability (hValue bits)
    _ = _ := by rw [hBase,mul_one]

end

end QSampVerif.HNTest.NativeMeasurement
