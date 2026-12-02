import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- Apply a rectangular local matrix, with independently laid-out input and output wires.
The spectator basis assignment is preserved. -/
def localMatrixBetweenWithSpectators {ι' α' : Type*}
    (output : ι ≃ α × β) (input : ι' ≃ α' × β) (A : Matrix α α' ℝ) : Matrix ι ι' ℝ :=
  (Matrix.blockDiagonal (fun _ : β => A)).submatrix output input

omit [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] in
theorem localMatrixBetweenWithSpectators_adjoint {ι' α' : Type*}
    (output : ι ≃ α × β) (input : ι' ≃ α' × β) (A : Matrix α α' ℝ) :
    (localMatrixBetweenWithSpectators output input A)ᴴ =
      localMatrixBetweenWithSpectators input output Aᴴ := by
  simp only [localMatrixBetweenWithSpectators, Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] in
theorem localMatrixBetweenWithSpectators_mul {ι' ι'' α' α'' : Type*}
    [Fintype ι'] [Fintype α'] (output : ι ≃ α × β) (middle : ι' ≃ α' × β) (input : ι'' ≃ α'' × β)
    (A : Matrix α α' ℝ) (B : Matrix α' α'' ℝ) :
    localMatrixBetweenWithSpectators output middle A * localMatrixBetweenWithSpectators middle input B =
      localMatrixBetweenWithSpectators output input (A * B) := by
  unfold localMatrixBetweenWithSpectators
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]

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

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] in
/-- In each spectator slice, the rectangular extension acts by the original local matrix. -/
theorem localMatrixBetweenWithSpectators_mulVec {ι' α' : Type*} [Fintype ι'] [Fintype α']
    (output : ι ≃ α × β) (input : ι' ≃ α' × β) (A : Matrix α α' ℝ) (v : ι' → ℝ)
    (x : ι) :
    (localMatrixBetweenWithSpectators output input A *ᵥ v) x =
      (A *ᵥ fun a => v (input.symm (a, (output x).2))) (output x).1 := by
  change (∑ y, Matrix.blockDiagonal (fun _ : β => A) (output x) (input y) * v y) =
    ∑ a, A (output x).1 a * v (input.symm (a, (output x).2))
  rw [Fintype.sum_equiv input _
    (fun p => Matrix.blockDiagonal (fun _ : β => A) (output x) p * v (input.symm p))
    (by intro y; simp), Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

omit [DecidableEq ι] [DecidableEq α] in
/-- In each spectator slice, the ambient operator acts by the original local operator. -/
theorem localMatrixWithSpectators_mulVec (layout : ι ≃ α × β) (A : Matrix α α ℝ) (v : ι → ℝ)
    (x : ι) :
    (localMatrixWithSpectators layout A *ᵥ v) x =
      (A *ᵥ fun a => v (layout.symm (a, (layout x).2))) (layout x).1 :=
  localMatrixBetweenWithSpectators_mulVec layout layout A v x

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] in
private theorem localSlice_localMatrixBetweenWithSpectators {ι' α' : Type*}
    [Fintype ι'] [Fintype α'] [DecidableEq ι'] [DecidableEq α']
    (output : ι ≃ α × β) (input : ι' ≃ α' × β)
    (A : Matrix α α' ℝ) (v : EuclideanSpace ℝ ι') (b : β) :
    localSlice output (Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output input A) v) b =
      Matrix.toEuclideanLin A (localSlice input v b) := by
  apply WithLp.ofLp_injective 2
  funext a
  change (localMatrixBetweenWithSpectators output input A *ᵥ v.ofLp) (output.symm (a, b)) = _
  rw [localMatrixBetweenWithSpectators_mulVec, Equiv.apply_symm_apply]
  rfl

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

/-- Extending an initialized approximation by the identity on spectator wires preserves
its error bound. The input can be entangled across the local and spectator registers. -/
theorem norm_initialized_sub_withSpectators_le {ι' α' : Type*}
    [Fintype ι'] [Fintype α'] [DecidableEq ι'] [DecidableEq α']
    (output : ι ≃ α × β) (input : ι' ≃ α' × β)
    (U : Matrix α α ℝ) (J : Matrix α α' ℝ) (A : Matrix α' α' ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x : EuclideanSpace ℝ α',
      ‖Matrix.toEuclideanLin U (Matrix.toEuclideanLin J x) -
        Matrix.toEuclideanLin J (Matrix.toEuclideanLin A x)‖ ≤ ε * ‖x‖)
    (x : EuclideanSpace ℝ ι') :
    ‖Matrix.toEuclideanLin (localMatrixWithSpectators output U)
        (Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output input J) x) -
      Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output input J)
        (Matrix.toEuclideanLin (localMatrixWithSpectators input A) x)‖ ≤ ε * ‖x‖ := by
  let u := Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output output U)
  let j := Matrix.toEuclideanLin (localMatrixBetweenWithSpectators output input J)
  let a := Matrix.toEuclideanLin (localMatrixBetweenWithSpectators input input A)
  change ‖u (j x) - j (a x)‖ ≤ ε * ‖x‖
  have hSlice (v w : EuclideanSpace ℝ ι) (b : β) :
      localSlice output (v - w) b = localSlice output v b - localSlice output w b := rfl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg x))).mp
  rw [norm_sq_eq_sum_localSlices output, mul_pow, norm_sq_eq_sum_localSlices input x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  simp only [hSlice, u, j, a, localSlice_localMatrixBetweenWithSpectators, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hError (localSlice input x b)) 2

end QSampVerif
