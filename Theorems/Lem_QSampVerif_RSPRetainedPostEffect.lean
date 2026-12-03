import Theorems.Lem_QSampVerif_RSPAdaptiveContinuationEffect
import Theorems.Lem_QSampVerif_NativeAdaptiveTerminalEffect
import Theorems.Lem_QSampVerif_RSPReferenceEffect

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open scoped Classical Matrix ComplexOrder MatrixOrder

noncomputable section

variable {r : ℕ} [NeZero r]

/-- Pull a bounded output event on the active computation wires back
through canonical Bell readout and copy preparation. The controller and
the terminal effect share only the chronological retained axes and labels. -/
def RetainedContinuation.effectWithFinal {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (log : RSPAttemptLog) : Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ :=
  if hKeep : r*r ≤ log.retained.length then
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let final (tr : Transcript) := if T.accept axes labels tr then liftReferenceEffect active (finish axes labels tr) else 0
    let Z := zeroAppendMatrix (r*r*9) q
    Zᴴ * adaptiveTerminalEffect ⟨r*r*9+q,T.steps⟩ (T.next axes labels) final 0 T.steps.length T.startTranscript * Z
  else 0

theorem RetainedContinuation.effectWithFinal_bounded {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (hFinish : ∀ axes labels tr, IndependentEnsembleHybrid.IsEffect (finish axes labels tr))
    (log : RSPAttemptLog) : IndependentEnsembleHybrid.IsEffect (T.effectWithFinal active finish log) := by
  let _ : DecidableEq (Qubits (r*r*9)) := Classical.decEq _
  let _ : DecidableEq (Qubits (r*r*9+q)) := Classical.decEq _
  by_cases hKeep : r*r ≤ log.retained.length
  · rw [effectWithFinal,dif_pos hKeep]
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let final (tr : Transcript) := if T.accept axes labels tr then liftReferenceEffect active (finish axes labels tr) else 0
    have hFinal (tr : Transcript) : IndependentEnsembleHybrid.IsEffect (final tr) := by
      unfold final
      split
      · exact liftReferenceEffect_bounded _ _ (hFinish _ _ _)
      · exact ⟨Matrix.PosSemidef.zero,by simpa only [sub_zero] using Matrix.PosSemidef.one⟩
    let Z := zeroAppendMatrix (r*r*9) q
    let F := adaptiveTerminalEffect ⟨r*r*9+q,T.steps⟩ (T.next axes labels) final 0 T.steps.length T.startTranscript
    have hF := adaptiveTerminalEffect_bounded ⟨r*r*9+q,T.steps⟩ (T.next axes labels) final hFinal 0 T.steps.length T.startTranscript
    have hZ : Zᴴ*Z = 1 := by
      refine (zeroAppendMatrix_isometry (r*r*9) q).trans ?_
      ext x y
      by_cases h : x = y <;> simp only [Matrix.one_apply,h,if_true,if_false]
    refine ⟨hF.1.conjTranspose_mul_mul_same Z,?_⟩
    have he := hF.2.conjTranspose_mul_mul_same Z
    change (Zᴴ * ((1 : Matrix (Qubits (r*r*9+q)) (Qubits (r*r*9+q)) ℂ)-F)*Z).PosSemidef at he
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hZ] using he
  · rw [effectWithFinal,dif_neg hKeep]
    exact ⟨Matrix.PosSemidef.zero,by simpa only [sub_zero] using Matrix.PosSemidef.one⟩

theorem RetainedContinuation.effectWithFinal_dependsOnLabels {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ) :
    RSPRetainedEffectDependsOnLabels (T.effectWithFinal active finish) := by
  intro w b log hKeep hAxes hLabel
  let K := rspTagLabelLog r w b
  have hK : r*r ≤ K.retained.length := tagLabelLog_keep w b
  have hW : axes K hK = axes log hKeep := by
    funext i
    unfold axes
    rw [show keptAtTagVertex r K hK ((rspTagVertexOrder r).symm i) = _ from tagLabelLog_entry w b ((rspTagVertexOrder r).symm i),hAxes]
  have hB : labels K hK = labels log hKeep := by
    funext i
    unfold labels
    rw [show keptAtTagVertex r K hK ((rspTagVertexOrder r).symm i) = _ from tagLabelLog_entry w b ((rspTagVertexOrder r).symm i),hLabel]
  rw [show rspTagLabelLog r w b = K from rfl,effectWithFinal,dif_pos hK,effectWithFinal,dif_pos hKeep,hW,hB]

/-- The retained effect evaluates the exact accepted compact output event
on every original Bell and copy report branch. -/
theorem RetainedContinuation.effectWithFinal_quad {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length) (ψ : QState (r*r*9)) :
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let P : Prover := ⟨r*r*9+q,T.steps⟩
    (quad (T.effectWithFinal active finish log) ψ).re =
      ∑ a : Path P 0 T.steps.length,
        let branch := adaptivePath P (T.next axes labels) 0 T.steps.length a T.startTranscript (appendZeroState ψ q)
        if T.accept axes labels branch.1 then
          (finish axes labels branch.1 * referenceMarginal active (Matrix.vecMulVec branch.2 (star branch.2))).trace.re
        else 0 := by
  intro axes labels P
  rw [effectWithFinal,dif_pos hKeep]
  have hPull (F : Matrix (Qubits (r*r*9+q)) (Qubits (r*r*9+q)) ℂ) :
      quad ((zeroAppendMatrix (r*r*9) q)ᴴ * F * zeroAppendMatrix (r*r*9) q) ψ = quad F (appendZeroState ψ q) := by
    rw [← zeroAppendMatrix_mulVec]
    unfold quad
    simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  rw [hPull,adaptiveTerminalEffect_quad,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  let branch := adaptivePath P (T.next axes labels) 0 T.steps.length a T.startTranscript (appendZeroState ψ q)
  change (quad (if T.accept axes labels branch.1 then liftReferenceEffect active (finish axes labels branch.1) else 0) branch.2).re =
    (if T.accept axes labels branch.1 then
      (finish axes labels branch.1 * referenceMarginal active (Matrix.vecMulVec branch.2 (star branch.2))).trace.re else 0)
  by_cases h : T.accept axes labels branch.1 = true
  · rw [if_pos h,if_pos h,quad_liftReferenceEffect]
  · simp [h,quad]

end

end QSampVerif.HNTest.NativeMeasurement
