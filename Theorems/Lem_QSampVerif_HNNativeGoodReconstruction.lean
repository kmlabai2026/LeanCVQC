import Theorems.Lem_QSampVerif_HNNativePreparationProjector
import Theorems.Lem_QSampVerif_HNNativeClassicalLabel
import Theorems.Lem_QSampVerif_HNNativeTwirlProjection

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix Kronecker

private theorem sourceProjector_orthogonal {M : Type*} [Fintype M] [DecidableEq M]
    (axes : Fin 9 → Axis) (v u : Qubits 9) :
    sourceExtractionProjector axes v M * sourceExtractionProjector axes u M =
      if v = u then sourceExtractionProjector axes v M else 0 := by
  by_cases he : v = u
  · subst u
    rw [if_pos rfl, sourceExtractionProjector_idempotent]
  · have hA := sourceBankState_mul axes v u
    rw [if_neg he] at hA
    have hMap : (sourceBankState axes v).map star * (sourceBankState axes u).map star = 0 := by
      ext x y
      have h := congrArg (fun A : Matrix (Qubits 9) (Qubits 9) ℂ => star (A x y)) hA
      simpa [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] using h
    rw [if_neg he]
    unfold sourceExtractionProjector
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, hA, hMap,
      flagProjector_mul, Bool.false_eq_true, Bool.true_eq_false, if_false, Matrix.kronecker_zero,
      Matrix.zero_kronecker, zero_add, add_zero]

private theorem retainedLayoutMatrix_dyad {n : ℕ} (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutMatrix (Matrix.vecMulVec (retainedSignedDataChart n ψ)
      (star (retainedSignedDataChart n ψ))) =
      Matrix.vecMulVec (retainedLayoutState n ψ) (star (retainedLayoutState n ψ)) := by
  ext x y
  rfl

/-- If a signed source branch passed the virtual preparation projector, the
native replacement measurement returns its original decoded label with certainty. -/
theorem goodSourceBranch_reconstructed {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (v : Qubits 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    let u := canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ
    let ρ := Matrix.vecMulVec (retainedSignedDataChart n u) (star (retainedSignedDataChart n u))
    retainedAnswerBlock v (classicalReconstruction axes ρ) =
      if v = preparationBits lab then retainedLayoutMatrix ρ else 0 := by
  dsimp only
  let u := canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ
  let state := retainedSignedDataChart n u
  let ρ := Matrix.vecMulVec state (star state)
  have hClean : RetainedCleanDensity ρ := by
    intro x y j h
    rcases h with hx | hy
    · have h0 : state x = 0 := retainedSignedDataChart_clean u x j hx
      simp only [ρ, Matrix.vecMulVec_apply, h0, zero_mul]
    · have h0 : state y = 0 := retainedSignedDataChart_clean u y j hy
      simp only [ρ, Matrix.vecMulVec_apply, Pi.star_apply, h0, star_zero, mul_zero]
  let P (v : Qubits 9) := sourceExtractionProjector axes v (RetainedMemory n)
  change retainedAnswerBlock v (classicalReconstruction axes ρ) = _
  rw [classicalReconstruction_branch axes v ρ hClean]
  have hρ : retainedLayoutMatrix ρ = Matrix.vecMulVec (retainedLayoutState n u) (star (retainedLayoutState n u)) :=
    retainedLayoutMatrix_dyad u
  rw [hρ]
  have hAct : P v *ᵥ retainedLayoutState n u =
      if v = preparationBits lab then retainedLayoutState n u else 0 := by
    simp only [u, retainedLayoutState_projector, P, Matrix.mulVec_mulVec, sourceProjector_orthogonal]
    split
    · rename_i hv
      rw [hv]
    · rw [Matrix.zero_mulVec]
  let z := retainedLayoutState n u
  let V := P v
  have hV : Vᴴ = V := sourceExtractionProjector_hermitian axes v (RetainedMemory n)
  change V * Matrix.vecMulVec z (star z) * V = _
  calc
    _ = V * Matrix.vecMulVec z (star z) * Vᴴ := congrArg (fun A => V * Matrix.vecMulVec z (star z) * A) hV.symm
    _ = Matrix.vecMulVec (V *ᵥ z) (star (V *ᵥ z)) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    _ = _ := by
      change Matrix.vecMulVec (P v *ᵥ retainedLayoutState n u) (star (P v *ᵥ retainedLayoutState n u)) = _
      rw [hAct]
      split <;> simp

private theorem classicalReconstruction_sum {n : ℕ} {I : Type*} [Fintype I] (axes : Fin 9 → Axis)
    (ρ : I → Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    classicalReconstruction axes (∑ i, ρ i) = ∑ i, classicalReconstruction axes (ρ i) := by
  unfold classicalReconstruction
  simp only [← reportPhaseWord_average, map_sum, Finset.smul_sum]
  exact Finset.sum_comm

private theorem retainedAnswerBlock_sum {n : ℕ} {I : Type*} [Fintype I] (v : Qubits 9)
    (ρ : I → Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    retainedAnswerBlock v (∑ i, ρ i) = ∑ i, retainedAnswerBlock v (ρ i) := by
  have h : retainedReportDensity v (∑ i, ρ i) = ∑ i, retainedReportDensity v (ρ i) := by
    ext x y
    simp only [retainedReportDensity, Matrix.submatrix_apply, Matrix.sum_apply]
  simp only [retainedAnswerBlock, h, Matrix.mul_sum, Matrix.sum_mul]

/-- On the physical outcome-forgotten good source, reconstructing the new
answer gives the original good labelled channel, exactly and without conditioning. -/
theorem physicalRetainedGoodDensity_reconstructed {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (v : Qubits 9) :
    let ℓ := Question.frameWidth 9
    let q := (preparationQuestion 9 axes).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    retainedAnswerBlock v (classicalReconstruction axes
        (physicalRetainedGoodDensity S κ L first B prep anchor axes decode)) =
      ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
        let lab := decodedLabel S κ L ℓ r q decode
        let u := canonicalPreparationProjector (Qubits n) axes lab *ᵥ (sourceSignedDilation B anchor *ᵥ φ r)
        let z := retainedSignedDataChart n u
        if v = preparationBits lab then retainedLayoutMatrix (Matrix.vecMulVec z (star z)) else 0 := by
  dsimp only
  simp only [physicalRetainedGoodDensity, classicalReconstruction_sum, retainedAnswerBlock_sum]
  exact Finset.sum_congr rfl fun r _ => goodSourceBranch_reconstructed axes _ v _

end QSampVerif.HNTest.NativeLabel
