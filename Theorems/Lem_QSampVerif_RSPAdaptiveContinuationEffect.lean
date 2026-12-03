import Theorems.Lem_QSampVerif_RSPHonestSelectedTagMass
import Theorems.Lem_QSampVerif_RSPFreshScratch
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid NativeFixedTranscript
open scoped Matrix Classical ComplexOrder

noncomputable section

private def zeroAppendBasis (m q : ℕ) (u : Qubits m) : Qubits (m+q) :=
  Fin.addCases (motive := fun _ => Bool) u (fun _ => false)

private theorem zeroAppendBasis_injective (m q : ℕ) : Function.Injective (zeroAppendBasis m q) := by
  intro x y h
  funext i
  simpa only [zeroAppendBasis,Fin.addCases_left] using congrFun h (Fin.castAdd q i)

/-- Isometric preparation of an extra zero workspace before the native
continuation starts, with the input coordinates in chronological order. -/
def zeroAppendMatrix (m q : ℕ) : Matrix (Qubits (m+q)) (Qubits m) ℂ :=
  Matrix.of fun x y => if x = zeroAppendBasis m q y then 1 else 0

private theorem zeroAppendBasis_split (m q : ℕ) (x : Qubits (m+q)) (y : Qubits m) :
    x = zeroAppendBasis m q y ↔ x ∘ Fin.castAdd q = y ∧ x ∘ Fin.natAdd m = fun _ => false := by
  constructor
  · rintro rfl
    exact ⟨funext fun i => by simp [zeroAppendBasis],funext fun i => by simp [zeroAppendBasis]⟩
  · rintro ⟨hData,hWork⟩
    funext i
    induction i using Fin.addCases with
    | left j => simpa only [zeroAppendBasis,Fin.addCases_left,Function.comp_apply] using congrFun hData j
    | right j => simpa only [zeroAppendBasis,Fin.addCases_right,Function.comp_apply] using congrFun hWork j

theorem zeroAppendMatrix_mulVec (m q : ℕ) (u : QState m) :
    zeroAppendMatrix m q *ᵥ u = appendZeroState u q := by
  funext x
  by_cases h : x ∘ Fin.natAdd m = fun _ => false
  · simp only [zeroAppendMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,zeroAppendBasis_split,h,and_true,ite_mul,
      one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,appendZeroState,zeroState,mul_one]
  · simp only [zeroAppendMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,zeroAppendBasis_split,h,and_false,if_false,
      zero_mul,Finset.sum_const_zero,appendZeroState,zeroState,mul_zero]

theorem zeroAppendMatrix_isometry (m q : ℕ) : (zeroAppendMatrix m q)ᴴ * zeroAppendMatrix m q = 1 := by
  ext x y
  simp only [Matrix.mul_apply, zeroAppendMatrix, Matrix.conjTranspose_apply, Matrix.of_apply,Matrix.one_apply]
  rw [Finset.sum_eq_single (zeroAppendBasis m q x)]
  · simp [(zeroAppendBasis_injective m q).eq_iff]
  · intro j _ hj
    simp [hj]
  · simp

private theorem quad_compress {I J : Type*} [Fintype I] [Fintype J] (K : Matrix J I ℂ)
    (E : Matrix J J ℂ) (x : I → ℂ) :
    quad (Kᴴ * E * K) x = quad E (K *ᵥ x) := by
  unfold quad
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

private theorem compress_effect {I J : Type*} [Fintype I] [Fintype J]
    (K : Matrix J I ℂ) (hK : Kᴴ * K = 1) (E : Matrix J J ℂ)
    (hE : IndependentEnsembleHybrid.IsEffect E) : IndependentEnsembleHybrid.IsEffect (Kᴴ * E * K) := by
  have h : (Kᴴ * ((1 : Matrix J J ℂ) - E) * K).PosSemidef :=
    hE.2.conjTranspose_mul_mul_same K
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hK] at h
  exact ⟨hE.1.conjTranspose_mul_mul_same K,h⟩

/-- Pull the whole adaptive judgment back through zero preparation.
The resulting bounded effect acts on the original data alone. -/
def adaptiveZeroEffect {m q : ℕ} (steps : List (RoundStep (m+q))) (next : Transcript → Str)
    (accept : Transcript → Bool) (tr : Transcript) : Matrix (Qubits m) (Qubits m) ℂ :=
  (zeroAppendMatrix m q)ᴴ * adaptiveEffect ⟨m+q,steps⟩ next accept 0 steps.length tr * zeroAppendMatrix m q

theorem adaptiveZeroEffect_bounded {m q : ℕ} (steps : List (RoundStep (m+q))) (next : Transcript → Str)
    (accept : Transcript → Bool) (tr : Transcript) : IndependentEnsembleHybrid.IsEffect (adaptiveZeroEffect steps next accept tr) := by
  let _ : DecidableEq (Qubits m) := Classical.decEq _
  have hK : (zeroAppendMatrix m q)ᴴ * zeroAppendMatrix m q = 1 := by
    ext x y
    have h := congrFun (congrFun (zeroAppendMatrix_isometry m q) x) y
    by_cases he : x = y
    · simpa only [Matrix.one_apply, he, if_true] using h
    · simpa only [Matrix.one_apply, he, if_false] using h
  exact compress_effect _ hK _ (adaptiveEffect_bounded ⟨m+q,steps⟩ next accept 0 steps.length tr)

theorem adaptiveZeroEffect_run {m q : ℕ} (steps : List (RoundStep (m+q))) (next : Transcript → Str)
    (accept : Transcript → Bool) (tr : Transcript) (u : QState m) :
    (quad (adaptiveZeroEffect steps next accept tr) u).re =
      runFrom (party next accept) ⟨m+q,steps⟩ (some [true]) 0 steps.length tr (appendZeroState u q) := by
  rw [adaptiveZeroEffect, quad_compress, zeroAppendMatrix_mulVec, runFrom_eq_adaptiveEffect]

variable {r : ℕ} [NeZero r]

/-- A retained continuation consumes only the chronological private axes
and labels. The native gate schedule runs on the nine-wire banks and its
own explicitly zeroed workspace. -/
structure RetainedContinuation (r q : ℕ) where
  steps : List (RoundStep (r * r * 9 + q))
  next : (Fin (r * r) → Fin 9 → Axis) → (Fin (r * r) → Qubits 9) → Transcript → Str
  accept : (Fin (r * r) → Fin 9 → Axis) → (Fin (r * r) → Qubits 9) → Transcript → Bool
  startTranscript : Transcript

namespace RetainedContinuation

def axes (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length) : Fin (r * r) → Fin 9 → Axis :=
  fun i => (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm i)).axes

def labels (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length) : Fin (r * r) → Qubits 9 :=
  fun i => (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm i)).label

def effect {q : ℕ} (T : RetainedContinuation r q) (log : RSPAttemptLog) :
    Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ :=
  if hKeep : r * r ≤ log.retained.length then
    adaptiveZeroEffect T.steps (T.next (axes log hKeep) (labels log hKeep))
      (T.accept (axes log hKeep) (labels log hKeep)) T.startTranscript
  else 0

theorem effect_bounded {q : ℕ} (T : RetainedContinuation r q) (log : RSPAttemptLog) :
    IndependentEnsembleHybrid.IsEffect (T.effect log) := by
  let _ : DecidableEq (Qubits (r*r*9)) := Classical.decEq _
  unfold effect
  split
  · exact adaptiveZeroEffect_bounded _ _ _ _
  · exact ⟨Matrix.PosSemidef.zero,by simpa only [sub_zero] using Matrix.PosSemidef.one⟩

theorem effect_dependsOnLabels {q : ℕ} (T : RetainedContinuation r q) :
    RSPRetainedEffectDependsOnLabels T.effect := by
  intro w b log hKeep hAxes hLabel
  let K := rspTagLabelLog r w b
  have hK : r * r ≤ K.retained.length := tagLabelLog_keep w b
  have hW : axes K hK = axes log hKeep := by
    funext i
    unfold axes
    rw [show keptAtTagVertex r K hK ((rspTagVertexOrder r).symm i) =
      _ from tagLabelLog_entry w b ((rspTagVertexOrder r).symm i), hAxes]
  have hB : labels K hK = labels log hKeep := by
    funext i
    unfold labels
    rw [show keptAtTagVertex r K hK ((rspTagVertexOrder r).symm i) =
      _ from tagLabelLog_entry w b ((rspTagVertexOrder r).symm i), hLabel]
  rw [show rspTagLabelLog r w b = K from rfl, effect, dif_pos hK, effect, dif_pos hKeep, hW, hB]

theorem effect_run {q : ℕ} (T : RetainedContinuation r q) (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (u : QState (r * r * 9)) :
    (quad (T.effect log) u).re =
      runFrom (party (T.next (axes log hKeep) (labels log hKeep)) (T.accept (axes log hKeep) (labels log hKeep)))
        ⟨r*r*9+q,T.steps⟩ (some [true]) 0 T.steps.length T.startTranscript (appendZeroState u q) := by
  rw [effect,dif_pos hKeep,adaptiveZeroEffect_run]

end RetainedContinuation

end

end QSampVerif.HNTest.NativeMeasurement
