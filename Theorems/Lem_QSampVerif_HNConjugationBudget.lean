import Theorems.Lem_QSampVerif_HNConjugationJointEffects

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem matrix_family_weight_neg (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (-M) ψ = familyBornWeight M ψ := by
  simp [familyBornWeight,bornWeight,Matrix.neg_mulVec,Pi.neg_apply,norm_neg]

private theorem matrix_family_weight_two (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight ((2 : ℂ) • M) ψ = 4 * familyBornWeight M ψ := by
  have h (x : I → ℂ) : bornWeight ((2 : ℂ) • x) = 4 * bornWeight x := by
    simp [bornWeight,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    norm_num
  simp only [familyBornWeight,Matrix.smul_mulVec,h,Finset.mul_sum]

private theorem matrix_family_weight_half_right (A B T : Matrix I I ℂ) (h : (2 : ℂ) • A = B)
    (ψ : J → I → ℂ) : familyBornWeight (A*T) ψ = familyBornWeight (B*T) ψ / 4 := by
  have hh : (2 : ℂ) • (A*T) = B*T := by rw [← Matrix.smul_mul,h]
  have hw := congrArg (fun M => familyBornWeight M ψ) hh
  rw [matrix_family_weight_two] at hw
  linarith

private theorem matrix_family_weight_half (A B : Matrix I I ℂ) (h : (2 : ℂ) • A = B)
    (ψ : J → I → ℂ) : familyBornWeight A ψ = familyBornWeight B ψ / 4 := by
  have hw := congrArg (fun M => familyBornWeight M ψ) h
  rw [matrix_family_weight_two] at hw
  linarith

private theorem matrix_family_weight_left [DecidableEq I] (R M : Matrix I I ℂ)
    (hR : Rᴴ * R = 1) (ψ : J → I → ℂ) : familyBornWeight (R*M) ψ = familyBornWeight M ψ := by
  unfold familyBornWeight
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mulVec_mulVec,bornWeight_isometry R hR]

private theorem matrix_family_weight_sub (M N : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (M-N) ψ ≤ 2 * familyBornWeight M ψ + 2 * familyBornWeight N ψ := by
  unfold familyBornWeight
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.sub_mulVec]
  exact bornWeight_sub_le _ _

variable [DecidableEq I]

/-- The controlled replacement has squared action norm
at most two, even before either observable is known to commute with Z. -/
theorem conjugation_controlled_block_weight (A B P₀ P₁ M : Matrix I I ℂ)
    (hA : Aᴴ*A=1) (hB : Bᴴ*B=1) (hP₀ : P₀ᴴ=P₀) (hP₁ : P₁ᴴ=P₁)
    (hP₀₂ : P₀*P₀=P₀) (hP₁₂ : P₁*P₁=P₁) (hSum : P₀+P₁=1) (ψ : J → I → ℂ) :
    familyBornWeight ((A*P₀+B*P₁)*M) ψ ≤ 2 * familyBornWeight M ψ := by
  unfold familyBornWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Matrix.mulVec_mulVec,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have h := bornWeight_add_le (A *ᵥ (P₀ *ᵥ (M *ᵥ ψ j))) (B *ᵥ (P₁ *ᵥ (M *ᵥ ψ j)))
  rw [bornWeight_isometry A hA,bornWeight_isometry B hB,← mul_add,
    bornWeight_control_projection_split P₀ P₁ hP₀ hP₁ hP₀₂ hP₁₂ hSum] at h
  exact h

/-- The missing-block commutation error in Lemma 4.9 is bounded by two
right-inserted errors of the original tested commutator with Z. -/
theorem conjugation_missing_block_commutation_bound (R M N P₀ P₁ : Matrix I I ℂ)
    (hSum : P₀+P₁=1) (flag : Bool) (ψ : J → I → ℂ) :
    let P := if flag then P₁ else P₀
    let Z := P₀-P₁
    familyBornWeight ((R*P-P*R)*(M-N)) ψ ≤
      (familyBornWeight ((R*Z-Z*R)*M) ψ + familyBornWeight ((R*Z-Z*R)*N) ψ) / 2 := by
  dsimp only
  let P := if flag then P₁ else P₀
  let Z := P₀-P₁
  let D := R*P-P*R
  let E := R*Z-Z*R
  have hZ := conjugation_control_commutator_exact R Z P₀ P₁ hSum rfl
  have hQuarter (T : Matrix I I ℂ) : familyBornWeight (D*T) ψ = familyBornWeight (E*T) ψ / 4 := by
    cases flag
    · exact matrix_family_weight_half_right D E T hZ.1 ψ
    · have ht := matrix_family_weight_half_right D (-E) T hZ.2 ψ
      rw [Matrix.neg_mul,matrix_family_weight_neg] at ht
      exact ht
  have h := matrix_family_weight_sub (D*M) (D*N) ψ
  rw [← Matrix.mul_sub,hQuarter M,hQuarter N] at h
  change familyBornWeight (D*(M-N)) ψ ≤ _
  linarith

/-- Bound the expansion error using the native characterized differences,
the control anticommutator, and each actual right insertion. -/
theorem conjugation_expansion_weight_by_clauses (U C A B R X P₀ P₁ : Matrix I I ℂ)
    (hA : Aᴴ*A=1) (hB : Bᴴ*B=1) (hR : Rᴴ*R=1) (hX : Xᴴ*X=1)
    (hP₀ : P₀ᴴ=P₀) (hP₁ : P₁ᴴ=P₁) (hP₀₂ : P₀*P₀=P₀) (hP₁₂ : P₁*P₁=P₁)
    (hSum : P₀+P₁=1) (ψ : J → I → ℂ) :
    let μ := fun M => familyBornWeight M ψ
    let Z := P₀-P₁
    let D := U-R*X
    let E := C-(A*P₀+B*P₁)
    let FA := A*Z-Z*A
    let FB := B*Z-Z*B
    let FR := R*Z-Z*R
    μ (conjugation_expansion_error U C A B R X P₀ P₁) ≤ 14 * (
      μ (D*C) + μ E + μ (E*U) + 2*μ D +
      μ ((X*A-A*X)*P₀) + μ ((X*B-B*X)*P₁) + μ (X*Z+Z*X)/2 +
      (μ (FA*X) + μ (FR*(A*X)) + μ (FB*X) + μ (FR*(B*X)) + μ (FA*(R*X)) + μ (FB*(R*X)))/4) := by
  dsimp only
  let μ := fun M => familyBornWeight M ψ
  let Z := P₀-P₁
  let D := U-R*X
  let E := C-(A*P₀+B*P₁)
  let FA := A*Z-Z*A
  let FB := B*Z-Z*B
  let FR := R*Z-Z*R
  let H := X*Z+Z*X
  have hAhalf := conjugation_control_commutator_exact A Z P₀ P₁ hSum rfl
  have hBhalf := conjugation_control_commutator_exact B Z P₀ P₁ hSum rfl
  have hRhalf := conjugation_control_commutator_exact R Z P₀ P₁ hSum rfl
  have hXhalf := conjugation_control_switch_exact X Z P₀ P₁ hSum rfl
  have hNeg (M : Matrix I I ℂ) : μ (-M) = μ M := matrix_family_weight_neg M ψ
  have hLeft (S M : Matrix I I ℂ) (h : Sᴴ*S=1) : μ (S*M) = μ M := matrix_family_weight_left S M h ψ
  have h2 : μ (R*X*E) = μ E := by rw [Matrix.mul_assoc,hLeft R _ hR,hLeft X _ hX]
  have h4 := conjugation_controlled_block_weight A B P₀ P₁ D hA hB hP₀ hP₁ hP₀₂ hP₁₂ hSum ψ
  have h5 : μ (R*(X*A-A*X)*P₀) = μ ((X*A-A*X)*P₀) := by rw [Matrix.mul_assoc,hLeft R _ hR]
  have h6 : μ (R*(X*B-B*X)*P₁) = μ ((X*B-B*X)*P₁) := by rw [Matrix.mul_assoc,hLeft R _ hR]
  have h7 : μ (R*A*(X*P₀-P₁*X)) = μ H/4 := by
    rw [Matrix.mul_assoc,hLeft R _ hR,hLeft A _ hA]
    exact matrix_family_weight_half _ H hXhalf.1 ψ
  have h8 : μ (R*B*(X*P₁-P₀*X)) = μ H/4 := by
    rw [Matrix.mul_assoc,hLeft R _ hR,hLeft B _ hB]
    exact (matrix_family_weight_half _ (-H) hXhalf.2 ψ).trans (congrArg (· / 4) (hNeg H))
  have h9 : μ (R*(A*P₁-P₁*A)*X) = μ (FA*X)/4 := by
    rw [Matrix.mul_assoc,hLeft R _ hR]
    have h := matrix_family_weight_half_right _ (-FA) X hAhalf.2 ψ
    rw [Matrix.neg_mul,matrix_family_weight_neg] at h
    exact h
  have h10 : μ ((R*P₁-P₁*R)*A*X) = μ (FR*(A*X))/4 := by
    rw [Matrix.mul_assoc]
    have h := matrix_family_weight_half_right _ (-FR) (A*X) hRhalf.2 ψ
    rw [Matrix.neg_mul,matrix_family_weight_neg] at h
    exact h
  have h11 : μ (R*(B*P₀-P₀*B)*X) = μ (FB*X)/4 := by
    rw [Matrix.mul_assoc,hLeft R _ hR]
    exact matrix_family_weight_half_right _ FB X hBhalf.1 ψ
  have h12 : μ ((R*P₀-P₀*R)*B*X) = μ (FR*(B*X))/4 := by
    rw [Matrix.mul_assoc]
    exact matrix_family_weight_half_right _ FR (B*X) hRhalf.1 ψ
  have h13 : μ ((A*P₀-P₀*A)*R*X) = μ (FA*(R*X))/4 := by
    rw [Matrix.mul_assoc]
    exact matrix_family_weight_half_right _ FA (R*X) hAhalf.1 ψ
  have h14 : μ ((B*P₁-P₁*B)*R*X) = μ (FB*(R*X))/4 := by
    rw [Matrix.mul_assoc]
    have h := matrix_family_weight_half_right _ (-FB) (R*X) hBhalf.2 ψ
    rw [Matrix.neg_mul,matrix_family_weight_neg] at h
    exact h
  refine (conjugation_expansion_error_family_weight U C A B R X P₀ P₁ ψ).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 14))
  simp only [conjugation_expansion_terms,Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  dsimp only [μ,D,E,Z,FA,FB,FR,H] at h2 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [matrix_family_weight_neg,h2,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,add_zero]
  linarith

/-- The literal half-reflection formulas used for the control projectors in
Protocol 4 form a complementary pair with exactly the original signed Z. -/
theorem conjugation_control_half_projections (Z : Matrix I I ℂ)
    (hAdj : Zᴴ = Z) (hSquare : Z*Z = 1) :
    let P₀ := (1 / 2 : ℂ) • (1+Z)
    let P₁ := (1 / 2 : ℂ) • (1-Z)
    P₀ᴴ=P₀ ∧ P₁ᴴ=P₁ ∧ P₀*P₀=P₀ ∧ P₁*P₁=P₁ ∧ P₀+P₁=1 ∧ P₀-P₁=Z := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,hAdj]
  · simp [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,hAdj]
  · simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one,hSquare]
    module
  · simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one,hSquare]
    module
  · module
  · module

end

end QSampVerif.HNTest
