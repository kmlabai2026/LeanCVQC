import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- Apply the local matrix on the acted-on wires and the identity on every spectator. -/
def localMatrixWithSpectators (layout : ι ≃ α × β) (A : Matrix α α ℝ) : Matrix ι ι ℝ :=
  (Matrix.blockDiagonal (fun _ : β => A)).submatrix layout layout

omit [Fintype ι] [Fintype α] [Fintype β] in
theorem localMatrixWithSpectators_one (layout : ι ≃ α × β) :
    localMatrixWithSpectators layout 1 = 1 := by
  change (Matrix.blockDiagonal (1 : β → Matrix α α ℝ)).submatrix layout layout = 1
  rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

omit [DecidableEq ι] [DecidableEq α] in
/-- The same wire layout can be used to embed every gate of a local composition. -/
theorem localMatrixWithSpectators_mul (layout : ι ≃ α × β) (A B : Matrix α α ℝ) :
    localMatrixWithSpectators layout (A * B) =
      localMatrixWithSpectators layout A * localMatrixWithSpectators layout B := by
  unfold localMatrixWithSpectators
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]

private noncomputable def localSlice (layout : ι ≃ α × β)
    (v : EuclideanSpace ℝ ι) (b : β) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun a => v.ofLp (layout.symm (a, b)))

omit [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
private theorem norm_sq_eq_sum_localSlices (layout : ι ≃ α × β)
    (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 = ∑ b, ‖localSlice layout v b‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  change (∑ x, (v.ofLp x) ^ 2) = ∑ b, ∑ a, (v.ofLp (layout.symm (a, b))) ^ 2
  rw [Fintype.sum_equiv layout _ (fun p => (v.ofLp (layout.symm p)) ^ 2) (by simp),
    Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq ι] [DecidableEq α] in
/-- In each spectator slice, the ambient operator acts by the original local operator. -/
theorem localMatrixWithSpectators_mulVec (layout : ι ≃ α × β) (A : Matrix α α ℝ) (v : ι → ℝ)
    (x : ι) :
    (localMatrixWithSpectators layout A *ᵥ v) x =
      (A *ᵥ fun a => v (layout.symm (a, (layout x).2))) (layout x).1 := by
  change (∑ y, Matrix.blockDiagonal (fun _ : β => A) (layout x) (layout y) * v y) =
    ∑ a, A (layout x).1 a * v (layout.symm (a, (layout x).2))
  rw [Fintype.sum_equiv layout _
    (fun p => Matrix.blockDiagonal (fun _ : β => A) (layout x) p * v (layout.symm p))
    (by intro x; simp), Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

private theorem localSlice_localMatrixWithSpectators (layout : ι ≃ α × β)
    (A : Matrix α α ℝ) (v : EuclideanSpace ℝ ι) (b : β) :
    localSlice layout (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout A) v) b =
      Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A (localSlice layout v b) := by
  apply WithLp.ofLp_injective 2
  funext a
  change (localMatrixWithSpectators layout A *ᵥ v.ofLp) (layout.symm (a, b)) = _
  rw [localMatrixWithSpectators_mulVec, Equiv.apply_symm_apply]
  rfl

/-- Extending a real operator by identity on spectator wires preserves its isometry property. -/
theorem norm_apply_localMatrixWithSpectators (layout : ι ≃ α × β) (A : Matrix α α ℝ)
    (hA : ∀ v, ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A v‖ = ‖v‖)
    (v : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout A) v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_sum_localSlices layout, norm_sq_eq_sum_localSlices layout]
  simp only [localSlice_localMatrixWithSpectators, hA]

/-- An operator's Euclidean norm bound holds on a larger register with spectator wires. -/
theorem opNorm_localMatrixWithSpectators_le (layout : ι ≃ α × β) (A : Matrix α α ℝ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout A)‖ ≤
      ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A‖ := by
  let B := Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg v))).mp
  rw [norm_sq_eq_sum_localSlices layout, mul_pow, norm_sq_eq_sum_localSlices layout v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [localSlice_localMatrixWithSpectators, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (localSlice layout v b)) 2

/-- Local synthesis error does not increase when both matrices are embedded on the same wires
of the enlarged register. -/
theorem opNorm_sub_localMatrixWithSpectators_le (layout : ι ≃ α × β) (A B : Matrix α α ℝ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout A) -
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (localMatrixWithSpectators layout B)‖ ≤
      ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) A -
        Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) B‖ := by
  have hSub : localMatrixWithSpectators layout (A - B) =
      localMatrixWithSpectators layout A - localMatrixWithSpectators layout B := by
    ext x y
    simp only [localMatrixWithSpectators, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal_apply]
    split <;> simp_all
  simpa only [hSub, map_sub] using opNorm_localMatrixWithSpectators_le layout (A - B)

end QSampVerif
