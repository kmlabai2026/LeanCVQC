import Theorems.Lem_QSampVerif_CompiledSwitching

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def stackControlProjections (P Q : Matrix I I ℂ) : Matrix (Bool × I) I ℂ :=
  fun b j => if b.1 then Q b.2 j else P b.2 j

/-- Squared state norm separates exactly across the two complementary
control projections, with no loss from a triangle inequality. -/
theorem bornWeight_control_projection_split (P Q : Matrix I I ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hSum : P + Q = 1) (x : I → ℂ) :
    bornWeight (P *ᵥ x) + bornWeight (Q *ᵥ x) = bornWeight x := by
  let E := stackControlProjections P Q
  have hE : Eᴴ * E = Pᴴ * P + Qᴴ * Q := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,Fintype.sum_prod_type,
      Fintype.sum_bool,E,stackControlProjections,Bool.false_eq_true,if_false,if_true,add_comm]
  rw [hP,hQ,hPP,hQQ,hSum] at hE
  have hWeight := bornWeight_isometry E hE x
  unfold bornWeight at hWeight ⊢
  simpa only [Matrix.mulVec, dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,E,stackControlProjections,
    Bool.false_eq_true,if_false,if_true,add_comm] using hWeight

private theorem complementary_projection_multiply_zero (P Q : Matrix I I ℂ) (hPP : P * P = P)
    (hSum : P + Q = 1) : P * Q = 0 ∧ Q * P = 0 := by
  have hEq : Q = 1 - P := by rw [← hSum]; abel
  rw [hEq,Matrix.mul_sub,Matrix.sub_mul,mul_one,one_mul,hPP,sub_self]
  exact ⟨rfl,rfl⟩

/-- The two projected conjugation defects contribute orthogonal Born masses
when they are combined into the control-block residual in (4.13). -/
theorem bornWeight_control_projection_mix (P Q : Matrix I I ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hSum : P + Q = 1) (x y : I → ℂ) :
    bornWeight (P *ᵥ x + Q *ᵥ y) = bornWeight (P *ᵥ x) + bornWeight (Q *ᵥ y) := by
  obtain ⟨hPQ,hQP⟩ := complementary_projection_multiply_zero P Q hPP hSum
  have h := bornWeight_control_projection_split P Q hP hQ hPP hQQ hSum (P *ᵥ x + Q *ᵥ y)
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hPP,hQQ,hPQ,hQP,Matrix.zero_mulVec,add_zero,zero_add] at h
  exact h.symm

private theorem insert_conjugating_reflection (R P D E : Matrix I I ℂ)
    (hR : Rᴴ * R = 1) (hIntertwine : R * D = E * R) (ψ : I → ℂ) :
    bornWeight ((P * D) *ᵥ ψ) ≤
      2 * bornWeight ((P * E) *ᵥ (R *ᵥ ψ)) + 2 * bornWeight (((R * P - P * R) * D) *ᵥ ψ) := by
  have hMatrix : R * (P * D) = (P * E) * R + (R * P - P * R) * D := by
    calc
      _ = P * (R * D) + (R * P - P * R) * D := by noncomm_ring
      _ = _ := by rw [hIntertwine,Matrix.mul_assoc]
  have hVec : R *ᵥ ((P * D) *ᵥ ψ) = ((P * E) *ᵥ (R *ᵥ ψ)) + (((R * P - P * R) * D) *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec,hMatrix,Matrix.add_mulVec,← Matrix.mulVec_mulVec]
  exact (bornWeight_isometry R hR _).symm.trans_le (by rw [hVec]; exact bornWeight_add_le _ _)

/-- The action Born weight summed over the original subnormalized report
branches of a state family. -/
noncomputable def familyBornWeight {J : Type*} [Fintype J] (M : Matrix I I ℂ) (ψ : J → I → ℂ) : ℝ :=
  ∑ j, bornWeight (M *ᵥ ψ j)

omit [DecidableEq I] in
private theorem familyBornWeight_nonneg {J : Type*} [Fintype J] (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    0 ≤ familyBornWeight M ψ := by
  unfold familyBornWeight bornWeight
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem family_projection_split {J : Type*} [Fintype J] (P Q M : Matrix I I ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hSum : P + Q = 1) (ψ : J → I → ℂ) :
    familyBornWeight (P * M) ψ + familyBornWeight (Q * M) ψ = familyBornWeight M ψ := by
  unfold familyBornWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Matrix.mulVec_mulVec] using
    bornWeight_control_projection_split P Q hP hQ hPP hQQ hSum (M *ᵥ ψ j)

private theorem family_projection_mix {J : Type*} [Fintype J] (P Q M N : Matrix I I ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hSum : P + Q = 1) (ψ : J → I → ℂ) :
    familyBornWeight (P * M + Q * N) ψ = familyBornWeight (P * M) ψ + familyBornWeight (Q * N) ψ := by
  unfold familyBornWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Matrix.mulVec_mulVec,← Matrix.add_mulVec] using
    bornWeight_control_projection_mix P Q hP hQ hPP hQQ hSum (M *ᵥ ψ j) (N *ᵥ ψ j)

omit [DecidableEq I] in
private theorem familyBornWeight_neg {J : Type*} [Fintype J] (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (-M) ψ = familyBornWeight M ψ := by
  simp [familyBornWeight,bornWeight,Matrix.neg_mulVec,Pi.neg_apply,norm_neg]

private theorem insert_conjugating_reflection_family {J : Type*} [Fintype J] (R P D E : Matrix I I ℂ)
    (hR : Rᴴ * R = 1) (hIntertwine : R * D = E * R) (ψ : J → I → ℂ) :
    familyBornWeight (P * D) ψ ≤
      2 * familyBornWeight ((P * E) * R) ψ + 2 * familyBornWeight ((R * P - P * R) * D) ψ := by
  unfold familyBornWeight
  rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simpa only [Matrix.mulVec_mulVec] using insert_conjugating_reflection R P D E hR hIntertwine (ψ j)

/-- HN Lemma 4.9's final bounds with switched estimates on the same full raw
family as the compiled consistency and cryptographic switching arguments. -/
theorem conjugation_relations_from_projected_family {J : Type*} [Fintype J] (A B R P₀ P₁ : Matrix I I ℂ)
    (hR : Rᴴ = R) (hRR : R * R = 1)
    (hP₀ : P₀ᴴ = P₀) (hP₁ : P₁ᴴ = P₁)
    (hP₀₂ : P₀ * P₀ = P₀) (hP₁₂ : P₁ * P₁ = P₁) (hSum : P₀ + P₁ = 1)
    (ψ : J → I → ℂ) (projected switch₀ switch₁ commute₀ commute₁ : ℝ)
    (hProj : familyBornWeight (P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) ψ ≤ projected)
    (hSwitch₀ : familyBornWeight ((P₀ * (A * R - R * B)) * R) ψ ≤
      2 * familyBornWeight (P₀ * (A * R - R * B)) ψ + switch₀)
    (hSwitch₁ : familyBornWeight ((P₁ * (R * A - B * R)) * R) ψ ≤
      2 * familyBornWeight (P₁ * (R * A - B * R)) ψ + switch₁)
    (hCommute₀ : familyBornWeight ((R * P₀ - P₀ * R) * (R * A - B * R)) ψ ≤ commute₀)
    (hCommute₁ : familyBornWeight ((R * P₁ - P₁ * R) * (A * R - R * B)) ψ ≤ commute₁) :
    familyBornWeight (R * A - B * R) ψ ≤ 4 * projected + 2 * switch₀ + 2 * commute₀ ∧
    familyBornWeight (A * R - R * B) ψ ≤ 4 * projected + 2 * switch₁ + 2 * commute₁ := by
  let D := R * A - B * R
  let E := A * R - R * B
  have hIso : Rᴴ * R = 1 := by rw [hR,hRR]
  have hFlip₀ : R * D = E * R := by
    simp only [D,E,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,hRR,one_mul]
    rw [Matrix.mul_assoc A R R,hRR,mul_one]
  have hFlip₁ : R * E = D * R := by
    simp only [D,E,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hRR,mul_one]
    rw [← Matrix.mul_assoc R R B,hRR,one_mul]
  have hNeg : P₀ * (R * B - A * R) = -(P₀ * E) := by simp only [E,Matrix.mul_sub,neg_sub]
  change familyBornWeight (P₀ * (R * B - A * R) + P₁ * D) ψ ≤ projected at hProj
  rw [family_projection_mix P₀ P₁ _ D hP₀ hP₁ hP₀₂ hP₁₂ hSum,hNeg,familyBornWeight_neg] at hProj
  have hMissing₀ := insert_conjugating_reflection_family R P₀ D E hIso hFlip₀ ψ
  have hMissing₁ := insert_conjugating_reflection_family R P₁ E D hIso hFlip₁ ψ
  have hFull₀ := family_projection_split P₀ P₁ D hP₀ hP₁ hP₀₂ hP₁₂ hSum ψ
  have hFull₁ := family_projection_split P₀ P₁ E hP₀ hP₁ hP₀₂ hP₁₂ hSum ψ
  have h₀ := familyBornWeight_nonneg (P₀ * E) ψ
  have h₁ := familyBornWeight_nonneg (P₁ * D) ψ
  change familyBornWeight ((P₀ * E) * R) ψ ≤ 2 * familyBornWeight (P₀ * E) ψ + switch₀ at hSwitch₀
  change familyBornWeight ((P₁ * D) * R) ψ ≤ 2 * familyBornWeight (P₁ * D) ψ + switch₁ at hSwitch₁
  change familyBornWeight ((R * P₀ - P₀ * R) * D) ψ ≤ commute₀ at hCommute₀
  change familyBornWeight ((R * P₁ - P₁ * R) * E) ψ ≤ commute₁ at hCommute₁
  change familyBornWeight D ψ ≤ _ ∧ familyBornWeight E ψ ≤ _
  constructor <;> linarith

/-- The final, state-dependent algebra in HN Lemma 4.9. The aggregate
projected residual is (4.13). The separate right-insertion comparison and
commutation errors are left as explicit hypotheses so the theorem can use
any checked compiled switching bounds. -/
theorem conjugation_relations_from_projected_blocks (A B R P₀ P₁ : Matrix I I ℂ)
    (hR : Rᴴ = R) (hRR : R * R = 1)
    (hP₀ : P₀ᴴ = P₀) (hP₁ : P₁ᴴ = P₁)
    (hP₀₂ : P₀ * P₀ = P₀) (hP₁₂ : P₁ * P₁ = P₁) (hSum : P₀ + P₁ = 1)
    (ψ : I → ℂ) (projected switch₀ switch₁ commute₀ commute₁ : ℝ)
    (hProj : bornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) *ᵥ ψ) ≤ projected)
    (hSwitch₀ : bornWeight ((P₀ * (A * R - R * B)) *ᵥ (R *ᵥ ψ)) ≤
      2 * bornWeight ((P₀ * (A * R - R * B)) *ᵥ ψ) + switch₀)
    (hSwitch₁ : bornWeight ((P₁ * (R * A - B * R)) *ᵥ (R *ᵥ ψ)) ≤
      2 * bornWeight ((P₁ * (R * A - B * R)) *ᵥ ψ) + switch₁)
    (hCommute₀ : bornWeight (((R * P₀ - P₀ * R) * (R * A - B * R)) *ᵥ ψ) ≤ commute₀)
    (hCommute₁ : bornWeight (((R * P₁ - P₁ * R) * (A * R - R * B)) *ᵥ ψ) ≤ commute₁) :
    bornWeight ((R * A - B * R) *ᵥ ψ) ≤ 4 * projected + 2 * switch₀ + 2 * commute₀ ∧
    bornWeight ((A * R - R * B) *ᵥ ψ) ≤ 4 * projected + 2 * switch₁ + 2 * commute₁ := by
  let φ (_ : Unit) := ψ
  have h := conjugation_relations_from_projected_family A B R P₀ P₁ hR hRR hP₀ hP₁ hP₀₂ hP₁₂ hSum
    φ projected switch₀ switch₁ commute₀ commute₁
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ] using hProj)
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ,← Matrix.mulVec_mulVec] using hSwitch₀)
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ,← Matrix.mulVec_mulVec] using hSwitch₁)
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ] using hCommute₀)
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ] using hCommute₁)
  simpa only [familyBornWeight,Fintype.sum_unique,φ] using h

end

end QSampVerif.HNTest
