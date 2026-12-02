import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false

namespace QSampVerif

/-- Reflect across the complement of the initial workspace, apply the inverse gate,
and reflect again. The final sign makes the success block positive at half scale. This is
the single-step robust oblivious amplification of Berry et al., arXiv:1412.4687, Eq. (16). -/
def obliviousAmplifier {R : Type*} [Ring R] (U V P : R) : R :=
  -(U * (1 - 2 * P) * V * (1 - 2 * P) * U)

private theorem compress_obliviousAmplifier {R : Type*} [Ring R] (U V P : R)
    (hUV : U * V = 1) (hVU : V * U = 1) (hP : P * P = P) :
    P * obliviousAmplifier U V P * P =
      3 • (P * U * P) - 4 • ((P * U * P) * (P * V * P) * (P * U * P)) := by
  simp only [obliviousAmplifier]
  have hInner : U * (1 - 2 * P) * V * (1 - 2 * P) * U =
      U * V * U - 2 * (U * P * V * U) - 2 * (U * V * P * U) + 4 * (U * P * V * P * U) := by
    noncomm_ring
  have hUPVU : U * P * V * U = U * P := by rw [mul_assoc (U * P), hVU, mul_one]
  rw [hInner, hUPVU, hUV, one_mul, one_mul]
  have hProj (W : R) : P * (P * W) = P * W := by rw [← mul_assoc, hP]
  simp only [mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hProj, hP]
  noncomm_ring
  simp only [hProj]
  abel

section Matrix

open scoped Matrix

/-- The accepted workspace block after one step of oblivious amplitude amplification.
`J` initializes the workspace and `R` extracts that workspace component. -/
theorem obliviousAmplifier_success_block {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (U V : Matrix β β ℝ)
    (J : Matrix β α ℝ) (R : Matrix α β ℝ)
    (hUV : U * V = 1) (hVU : V * U = 1) (hRJ : R * J = 1) :
    R * obliviousAmplifier U V (J * R) * J =
      3 • (R * U * J) - 4 • ((R * U * J) * (R * V * J) * (R * U * J)) := by
  let P := J * R
  have hProj (W : Matrix α α ℝ) : R * (J * W) = W := by
    rw [← Matrix.mul_assoc, hRJ, Matrix.one_mul]
  have hP : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc J R, ← Matrix.mul_assoc R J, hRJ, Matrix.one_mul]
  have hRP : R * P = R := by
    dsimp [P]
    rw [← Matrix.mul_assoc, hRJ, Matrix.one_mul]
  have hPJ : P * J = J := by
    dsimp [P]
    rw [Matrix.mul_assoc, hRJ, Matrix.mul_one]
  have hRProj (W : Matrix β α ℝ) : R * (P * W) = R * W := by
    rw [← Matrix.mul_assoc, hRP]
  calc
    _ = R * (P * obliviousAmplifier U V P * P) * J := by
      simp only [Matrix.mul_assoc, hPJ, hRProj]
      rfl
    _ = _ := by
      rw [compress_obliviousAmplifier U V P hUV hVU hP]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        P, Matrix.mul_assoc, hRJ, Matrix.mul_one, hProj]

end Matrix

open scoped InnerProductSpace

/-- Approximation in the accepted block controls the entire amplified state, including any
workspace leakage. `read` is adjoint to workspace initialization. -/
theorem norm_initialized_sub_le_of_compressed_error
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (init : E →ₗᵢ[ℝ] F) (read : F → E)
    (hPair : ∀ v x, ⟪v, init x⟫_ℝ = ⟪read v, x⟫_ℝ)
    (ideal : E →ₗᵢ[ℝ] E) (actual : F →ₗᵢ[ℝ] F) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x, ‖read (actual (init x)) - ideal x‖ ≤ ε * ‖x‖) (x : E) :
    ‖actual (init x) - init (ideal x)‖ ≤ Real.sqrt (2 * ε) * ‖x‖ := by
  let v := actual (init x)
  let y := ideal x
  have hy : ‖y‖ = ‖x‖ := ideal.norm_map x
  have hv : ‖v‖ = ‖x‖ := (actual.norm_map (init x)).trans (init.norm_map x)
  have hCross : ⟪read v - y, y⟫_ℝ = ⟪read v, y⟫_ℝ - ‖x‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hy]
  have hInner : |⟪read v - y, y⟫_ℝ| ≤ ε * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖read v - y‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ (ε * ‖x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (hError x) (norm_nonneg _)
      _ = _ := by rw [hy]; ring
  change ‖v - init y‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, hPair, hv, init.norm_map, hy]
  have hlower := (neg_le_neg hInner).trans (neg_abs_le _)
  rw [hCross] at hlower
  nlinarith only [hlower]


/-- The polynomial realized by the successful workspace block. -/
def obliviousSignal {A : Type*} [Ring A] [Star A] [SMul ℝ A] (B : A) : A :=
  (3 : ℝ) • B - (4 : ℝ) • (B * star B * B)

/-- At scale one-half the amplified signal is the original isometry. -/
theorem obliviousSignal_half {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] (A₀ : A) (hA : star A₀ * A₀ = 1) :
    obliviousSignal ((1 / 2 : ℝ) • A₀) = A₀ := by
  have hTriple : ((1 / 2 : ℝ) • A₀) * star ((1 / 2 : ℝ) • A₀) * ((1 / 2 : ℝ) • A₀) =
      (1 / 8 : ℝ) • A₀ := by
    simp only [star_smul, star_trivial, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, mul_assoc, hA, mul_one]
    norm_num
  rw [obliviousSignal, hTriple]
  simp only [smul_smul, ← sub_smul]
  norm_num

private theorem norm_mul3_le {A : Type*} [NormedRing A] (a b c : A) :
    ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- Amplification is Lipschitz on contraction blocks. -/
theorem norm_obliviousSignal_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [NormedStarGroup A] (B C : A) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖obliviousSignal B - obliviousSignal C‖ ≤ 15 * ‖B - C‖ := by
  have hTriple : B * star B * B - C * star C * C =
      (B - C) * star B * B + C * (star B - star C) * B + C * star C * (B - C) := by
    noncomm_ring
  have hStarB : ‖star B‖ ≤ 1 := by simpa only [norm_star]
  have hStarC : ‖star C‖ ≤ 1 := by simpa only [norm_star]
  have h₁ : ‖(B - C) * star B * B‖ ≤ ‖B - C‖ := by
    calc
      _ ≤ ‖B - C‖ * ‖star B‖ * ‖B‖ := norm_mul3_le _ _ _
      _ ≤ ‖B - C‖ * 1 * 1 := by gcongr
      _ = _ := by simp
  have h₂ : ‖C * (star B - star C) * B‖ ≤ ‖B - C‖ := by
    calc
      _ ≤ ‖C‖ * ‖star B - star C‖ * ‖B‖ := norm_mul3_le _ _ _
      _ ≤ 1 * ‖B - C‖ * 1 := by
        rw [← star_sub, norm_star]
        gcongr
      _ = _ := by simp
  have h₃ : ‖C * star C * (B - C)‖ ≤ ‖B - C‖ := by
    calc
      _ ≤ ‖C‖ * ‖star C‖ * ‖B - C‖ := norm_mul3_le _ _ _
      _ ≤ 1 * 1 * ‖B - C‖ := by gcongr
      _ = _ := by simp
  have hTripleBound : ‖B * star B * B - C * star C * C‖ ≤ 3 * ‖B - C‖ := by
    rw [hTriple]
    calc
      _ ≤ ‖(B - C) * star B * B‖ + ‖C * (star B - star C) * B‖ + ‖C * star C * (B - C)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith only [h₁, h₂, h₃]
  have hDiff : obliviousSignal B - obliviousSignal C =
      (3 : ℝ) • (B - C) - (4 : ℝ) • (B * star B * B - C * star C * C) := by
    simp only [obliviousSignal, smul_sub]
    abel
  rw [hDiff]
  calc
    _ ≤ ‖(3 : ℝ) • (B - C)‖ + ‖(4 : ℝ) • (B * star B * B - C * star C * C)‖ := norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith only [hTripleBound]

/-- Error on a contraction block transfers to the success amplitude at half scale. -/
theorem norm_obliviousSignal_sub_isometry_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [NormedStarGroup A] [StarModule ℝ A]
    (B A₀ : A) (hB : ‖B‖ ≤ 1) (hA₀ : ‖A₀‖ ≤ 1) (hIso : star A₀ * A₀ = 1) :
    ‖obliviousSignal B - A₀‖ ≤ 15 * ‖B - (1 / 2 : ℝ) • A₀‖ := by
  nth_rw 1 [← obliviousSignal_half A₀ hIso]
  have hHalf : ‖(1 / 2 : ℝ) • A₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith only [hA₀]
  exact norm_obliviousSignal_sub_le B ((1 / 2 : ℝ) • A₀) hB hHalf


/-- An operator-norm form of the leakage bound on the initialized workspace. -/
theorem opNorm_initialized_sub_le_of_compressed_error
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (init : E →ₗᵢ[ℝ] F) (read : F → E)
    (hPair : ∀ v x, ⟪v, init x⟫_ℝ = ⟪read v, x⟫_ℝ)
    (ideal : E →ₗᵢ[ℝ] E) (actual : F →ₗᵢ[ℝ] F) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x, ‖read (actual (init x)) - ideal x‖ ≤ ε * ‖x‖) :
    ‖actual.toContinuousLinearMap.comp init.toContinuousLinearMap -
      init.toContinuousLinearMap.comp ideal.toContinuousLinearMap‖ ≤ Real.sqrt (2 * ε) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  exact norm_initialized_sub_le_of_compressed_error init read hPair ideal actual ε hε hError x

/-- Compare an exact circuit with a circuit that may leak from its initialized workspace.
The approximation hypotheses concern only states in the initialized subspace. -/
theorem norm_initialized_gateSequence_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (init : E →ₗᵢ[ℝ] F) (gates : List ((E →ₗᵢ[ℝ] E) × (F →ₗᵢ[ℝ] F)))
    (error : ((E →ₗᵢ[ℝ] E) × (F →ₗᵢ[ℝ] F)) → ℝ)
    (hError : ∀ p ∈ gates, ∀ x, ‖p.2 (init x) - init (p.1 x)‖ ≤ error p * ‖x‖)
    (x : E) (v : F) :
    ‖gates.foldl (fun w p => p.2 w) v - init (gates.foldl (fun w p => p.1 w) x)‖ ≤
      ‖v - init x‖ + (gates.map error).sum * ‖x‖ := by
  induction gates generalizing x v with
  | nil => simp
  | cons p tail ih =>
    have hStep : ‖p.2 v - init (p.1 x)‖ ≤ ‖v - init x‖ + error p * ‖x‖ := by
      rw [show p.2 v - init (p.1 x) =
          p.2 (v - init x) + (p.2 (init x) - init (p.1 x)) by rw [map_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [p.2.norm_map]
      exact add_le_add le_rfl (hError p List.mem_cons_self x)
    have hTail := ih (fun q hq => hError q (List.mem_cons_of_mem p hq)) (p.1 x) (p.2 v)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine hTail.trans ?_
    rw [p.1.norm_map, add_mul]
    linarith only [hStep]


open scoped Matrix Matrix.Norms.L2Operator

private theorem inner_matrix_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (J : Matrix β α ℝ)
    (v : EuclideanSpace ℝ β) (x : EuclideanSpace ℝ α) :
    ⟪v, Matrix.toEuclideanLin J x⟫_ℝ = ⟪Matrix.toEuclideanLin Jᴴ v, x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  change (J *ᵥ x.ofLp) ⬝ᵥ v.ofLp = x.ofLp ⬝ᵥ (Jᵀ *ᵥ v.ofLp)
  rw [dotProduct_comm (J *ᵥ x.ofLp) v.ofLp]
  exact (Matrix.dotProduct_transpose_mulVec J x.ofLp v.ofLp).symm

private noncomputable def matrixLinearIsometry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (J : Matrix β α ℝ) (hJ : Jᴴ * J = 1) :
    EuclideanSpace ℝ α →ₗᵢ[ℝ] EuclideanSpace ℝ β where
  toLinearMap := Matrix.toEuclideanLin J
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matrix_apply]
    have hId : Matrix.toEuclideanLin Jᴴ (Matrix.toEuclideanLin J x) = x := by
      apply WithLp.ofLp_injective 2
      change Jᴴ *ᵥ (J *ᵥ x.ofLp) = x.ofLp
      rw [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
    rw [hId]

private theorem matrixLinearIsometry_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (J : Matrix β α ℝ) (hJ : Jᴴ * J = 1)
    (v : EuclideanSpace ℝ α) : matrixLinearIsometry J hJ v = Matrix.toEuclideanLin J v := rfl

private theorem opNorm_matrix_le_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (J : Matrix β α ℝ) (hJ : Jᴴ * J = 1) : ‖J‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact (matrixLinearIsometry J hJ).norm_map v |>.le

private theorem star_mul_self_obliviousAmplifier {A : Type*} [Ring A] [StarRing A]
    (U P : A) (hU : star U * U = 1) (hU' : U * star U = 1)
    (hP : P * P = P) (hP' : star P = P) :
    star (obliviousAmplifier U (star U) P) * obliviousAmplifier U (star U) P = 1 := by
  let S := 1 - 2 * P
  have hSStar : star S = S := by
    simp only [S, star_sub, star_one, star_mul, star_ofNat, hP']
    noncomm_ring
  have hS : star S * S = 1 := by
    rw [hSStar]
    have hExpansion : S * S = 1 - 4 * P + 4 * (P * P) := by
      dsimp only [S]
      noncomm_ring
    rw [hExpansion, hP]
    abel
  have hV : star (star U) * star U = 1 := by rwa [star_star]
  have hMul (X Y : A) (hX : star X * X = 1) (hY : star Y * Y = 1) :
      star (X * Y) * (X * Y) = 1 := by
    rw [star_mul, mul_assoc (star Y), ← mul_assoc (star X), hX, one_mul, hY]
  change star (-(U * S * star U * S * U)) * -(U * S * star U * S * U) = 1
  rw [star_neg, neg_mul_neg]
  exact hMul _ U (hMul _ S (hMul _ (star U) (hMul U S hU hS) hV) hS) hU

/-- An orthogonal block encoding near half an orthogonal target yields a full initialized
amplitude error at most `√(30δ)` after one oblivious amplitude amplification step. -/
theorem norm_obliviousAmplifier_initialized_sub_le
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix β β ℝ) (J : Matrix β α ℝ) (A : Matrix α α ℝ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hJ : Jᴴ * J = 1) (hA : Aᴴ * A = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hApprox : ‖Jᴴ * U * J - (1 / 2 : ℝ) • A‖ ≤ δ)
    (x : EuclideanSpace ℝ α) :
    ‖Matrix.toEuclideanLin (obliviousAmplifier U Uᴴ (J * Jᴴ)) (Matrix.toEuclideanLin J x) -
      Matrix.toEuclideanLin J (Matrix.toEuclideanLin A x)‖ ≤ Real.sqrt (30 * δ) * ‖x‖ := by
  let P := J * Jᴴ
  let W := obliviousAmplifier U Uᴴ P
  let B := Jᴴ * U * J
  have hP : P * P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hP' : star P = P := by
    change (J * Jᴴ)ᴴ = J * Jᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hW : Wᴴ * W = 1 := star_mul_self_obliviousAmplifier U P hU hU' hP hP'
  have hBStar : Jᴴ * Uᴴ * J = star B := by
    change Jᴴ * Uᴴ * J = (Jᴴ * U * J)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hSignal : Jᴴ * W * J = obliviousSignal B := by
    rw [show Jᴴ * W * J = Jᴴ * obliviousAmplifier U Uᴴ (J * Jᴴ) * J by rfl,
      obliviousAmplifier_success_block U Uᴴ J Jᴴ hU' hU hJ, hBStar]
    change (3 : ℕ) • B - (4 : ℕ) • (B * star B * B) = _
    norm_num [obliviousSignal, ← Nat.cast_smul_eq_nsmul ℝ]
  have hB : ‖B‖ ≤ 1 := by
    have hJ₁ := opNorm_matrix_le_one J hJ
    have hJ₂ : ‖Jᴴ‖ ≤ 1 := Matrix.l2_opNorm_conjTranspose J ▸ hJ₁
    have hU₁ := opNorm_matrix_le_one U hU
    calc
      _ ≤ (‖Jᴴ‖ * ‖U‖) * ‖J‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = _ := by norm_num
  have hAmplifiedError : ‖Jᴴ * W * J - A‖ ≤ 15 * δ := by
    rw [hSignal]
    exact (norm_obliviousSignal_sub_isometry_le B A hB (opNorm_matrix_le_one A hA) hA).trans
      (mul_le_mul_of_nonneg_left hApprox (by norm_num))
  have hStateBound (v : EuclideanSpace ℝ α) :
      ‖Matrix.toEuclideanLin Jᴴ (Matrix.toEuclideanLin W (Matrix.toEuclideanLin J v)) -
        Matrix.toEuclideanLin A v‖ ≤ (15 * δ) * ‖v‖ := by
    have hOp := Matrix.l2_opNorm_mulVec (Jᴴ * W * J - A) v
    have hVec : Matrix.toEuclideanLin Jᴴ (Matrix.toEuclideanLin W (Matrix.toEuclideanLin J v)) -
        Matrix.toEuclideanLin A v = (EuclideanSpace.equiv α ℝ).symm ((Jᴴ * W * J - A) *ᵥ v.ofLp) := by
      apply WithLp.ofLp_injective 2
      change Jᴴ *ᵥ (W *ᵥ (J *ᵥ v.ofLp)) - A *ᵥ v.ofLp = (Jᴴ * W * J - A) *ᵥ v.ofLp
      simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hVec]
    exact hOp.trans (mul_le_mul_of_nonneg_right hAmplifiedError (norm_nonneg _))
  have hFull := norm_initialized_sub_le_of_compressed_error
    (matrixLinearIsometry J hJ) (Matrix.toEuclideanLin Jᴴ) (inner_matrix_apply J)
    (matrixLinearIsometry A hA) (matrixLinearIsometry W hW) (15 * δ) (by positivity) hStateBound x
  simpa only [matrixLinearIsometry_apply, W, P, show 2 * (15 * δ) = 30 * δ by ring] using hFull


section CleanEmbedding

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- When the compression of an isometry to a clean subspace is itself an isometry,
the ambient operator preserves that subspace exactly. -/
theorem mul_clean_embedding_of_compressed_isometry
    (U : Matrix γ γ ℝ) (K : Matrix γ β ℝ) (A : Matrix β β ℝ)
    (hU : Uᴴ * U = 1) (hK : Kᴴ * K = 1) (hA : Aᴴ * A = 1)
    (hCompression : Kᴴ * U * K = A) :
    U * K = K * A := by
  have hAdj : Kᴴ * Uᴴ * K = Aᴴ := by
    have h := congrArg Matrix.conjTranspose hCompression
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
  have hUU : (U * K)ᴴ * (U * K) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, hK]
  have hUA : (U * K)ᴴ * (K * A) = 1 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (Kᴴ * Uᴴ) K A, hAdj, hA]
  have hAU : (K * A)ᴴ * (U * K) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Aᴴ Kᴴ, ← Matrix.mul_assoc Kᴴ U K,
      hCompression, hA]
  have hAA : (K * A)ᴴ * (K * A) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Kᴴ K, hK, Matrix.one_mul, hA]
  have hGram : (U * K - K * A)ᴴ * (U * K - K * A) = 0 := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hUU, hUA, hAU, hAA]
    abel
  have hNorm := Matrix.l2_opNorm_conjTranspose_mul_self (U * K - K * A)
  rw [hGram, norm_zero] at hNorm
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hNorm.symm).elim id id))

omit [DecidableEq α] in
/-- An implemented reflection may differ outside the clean workspace. Its action on the
clean subspace suffices for the initialized oblivious amplification identity. -/
theorem obliviousAmplifier_eq_on_clean_embedding
    (U V F N : Matrix γ γ ℝ) (K : Matrix γ β ℝ) (J₀ : Matrix β α ℝ)
    (U₀ V₀ : Matrix β β ℝ)
    (hVU : V * U = 1) (hUV₀ : U₀ * V₀ = 1) (hK : Kᴴ * K = 1)
    (hU : U * K = K * U₀) (hF : F * K = K * (1 - 2 * (J₀ * J₀ᴴ))) (hN : N * K = -K) :
    N * (U * F * V * F * U) * (K * J₀) =
      obliviousAmplifier U V ((K * J₀) * (K * J₀)ᴴ) * (K * J₀) := by
  let R : Matrix γ γ ℝ := 1 - 2 * ((K * J₀) * (K * J₀)ᴴ)
  let R₀ : Matrix β β ℝ := 1 - 2 * (J₀ * J₀ᴴ)
  have hV : V * K = K * V₀ := by
    calc
      _ = (V * K) * (U₀ * V₀) := by rw [hUV₀, Matrix.mul_one]
      _ = (V * (K * U₀)) * V₀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hU, ← Matrix.mul_assoc V U K, hVU, Matrix.one_mul]
  have hProject : ((K * J₀) * (K * J₀)ᴴ) * K = K * (J₀ * J₀ᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hK, Matrix.mul_one]
  have hR : R * K = K * R₀ := by
    simp only [R, R₀, two_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hProject]
  have hMove (A : Matrix γ γ ℝ) (B : Matrix β β ℝ) (h : A * K = K * B) (M : Matrix β α ℝ) :
      A * (K * M) = K * (B * M) := by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hNMove (M : Matrix β α ℝ) : N * (K * M) = -(K * M) := by
    rw [← Matrix.mul_assoc, hN, Matrix.neg_mul]
  change N * (U * F * V * F * U) * (K * J₀) = -(U * R * V * R * U) * (K * J₀)
  simp only [Matrix.neg_mul, Matrix.mul_assoc, hMove U U₀ hU, hMove V V₀ hV,
    hMove F R₀ hF, hMove R R₀ hR, hNMove]

end CleanEmbedding

end QSampVerif
