import Theorems.Lem_QSampVerif_CompiledSwitching

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A satisfied signed three-variable constraint gives a word relation on
the retained state once its three recorded bits are approximately reproduced. -/
theorem signedConstraint_branch (U V W : Matrix A A ℂ)
    (hU : Uᴴ * U = 1) (p q r d : Bool) (hParity : xor (xor p q) r = d) (ψ : A → ℂ) :
    bornWeight ((U * V - answerSign d • W) *ᵥ ψ) ≤ 4 * (
      bornWeight (U *ᵥ ψ - answerSign p • ψ) +
      bornWeight (V *ᵥ ψ - answerSign q • ψ) +
      bornWeight (W *ᵥ ψ - answerSign r • ψ)) := by
  let a := answerSign p
  let b := answerSign q
  let c := answerSign r
  let s := answerSign d
  let u := U *ᵥ ψ - a • ψ
  let v := V *ᵥ ψ - b • ψ
  let w := W *ᵥ ψ - c • ψ
  have hSign : s * c = b * a := by
    subst d
    cases p <;> cases q <;> cases r <;> norm_num [s, a, b, c, answerSign]
  have hSum : (U * V - s • W) *ᵥ ψ = b • u + U *ᵥ v - s • w := by
    simp only [u, v, w, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, smul_sub, smul_smul, hSign]
    abel
  have h := bornWeight_add_three_le (b • u) (U *ᵥ v) (-(s • w))
  have hNeg : bornWeight (-(s • w)) = bornWeight (s • w) := by
    simp only [bornWeight, Pi.neg_apply, norm_neg]
  rw [hNeg, bornWeight_answerSign q, bornWeight_answerSign d, bornWeight_isometry U hU] at h
  rw [hSum, sub_eq_add_neg]
  exact h

/-- With a correctly recorded eigenvalue for each operand, the two
observables approximately commute on that record. -/
theorem commutation_branch (U V : Matrix A A ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (p q : Bool) (ψ : A → ℂ) :
    bornWeight ((U * V - V * U) *ᵥ ψ) ≤ 16 * (
      bornWeight (U *ᵥ ψ - answerSign p • ψ) + bornWeight (V *ᵥ ψ - answerSign q • ψ)) := by
  let s := answerSign (xor p q) • (1 : Matrix A A ℂ)
  have h₁ := signedConstraint_branch U V 1 hU p q false (xor p q) (by simp) ψ
  have h₂ := signedConstraint_branch V U 1 hV q p false (xor p q) (by simp [Bool.xor_comm]) ψ
  simp only [Matrix.one_mulVec, show answerSign false = 1 from rfl, one_smul, sub_self] at h₁ h₂
  have hZero : bornWeight (0 : A → ℂ) = 0 := by simp [bornWeight]
  rw [hZero, add_zero] at h₁ h₂
  change bornWeight ((U * V - s) *ᵥ ψ) ≤ _ at h₁
  change bornWeight ((V * U - s) *ᵥ ψ) ≤ _ at h₂
  have h := bornWeight_sub_le ((U * V - s) *ᵥ ψ) ((V * U - s) *ᵥ ψ)
  have hDiff : ((U * V - s) *ᵥ ψ) - ((V * U - s) *ᵥ ψ) = (U * V - V * U) *ᵥ ψ := by
    rw [← Matrix.sub_mulVec]
    congr 1
    abel
  rw [hDiff] at h
  linarith

/-- The six signed Magic Square line relations imply the anticommutator
bound for the two designated cells. Three line errors include the
right-hand operator insertions supplied by the native switching argument. -/
theorem magicSquare_anticommutator_le (M : Fin 3 → Fin 3 → Matrix A A ℂ)
    (hM : ∀ i j, (M i j)ᴴ * M i j = 1) (ψ : A → ℂ) :
    bornWeight ((M 0 1 * M 1 0 + M 1 0 * M 0 1) *ᵥ ψ) ≤ 8 * (
      (bornWeight ((M 0 1 - M 0 0 * M 0 2) *ᵥ (M 1 0 *ᵥ ψ)) +
        bornWeight ((M 1 0 - M 1 2 * M 1 1) *ᵥ ψ) +
        bornWeight ((M 0 2 * M 1 2 + M 2 2) *ᵥ (M 1 1 *ᵥ ψ))) +
      (bornWeight ((M 1 0 - M 0 0 * M 2 0) *ᵥ (M 0 1 *ᵥ ψ)) +
        bornWeight ((M 0 1 - M 2 1 * M 1 1) *ᵥ ψ) +
        bornWeight ((M 2 0 * M 2 1 - M 2 2) *ᵥ (M 1 1 *ᵥ ψ)))) := by
  let u := M 0 0
  let a := M 0 1
  let b := M 1 0
  let c := M 1 1
  let d := M 2 2
  let x := M 0 2
  let y := M 1 2
  let z := M 2 0
  let w := M 2 1
  let l₁ := (a - u * x) *ᵥ (b *ᵥ ψ)
  let l₂ := (b - y * c) *ᵥ ψ
  let l₃ := (x * y + d) *ᵥ (c *ᵥ ψ)
  let r₁ := (b - u * z) *ᵥ (a *ᵥ ψ)
  let r₂ := (a - w * c) *ᵥ ψ
  let r₃ := (z * w - d) *ᵥ (c *ᵥ ψ)
  have hLeft : (a * b + u * d * c) *ᵥ ψ = l₁ + u *ᵥ (x *ᵥ l₂) + u *ᵥ l₃ := by
    simp only [l₁, l₂, l₃, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hRight : (b * a - u * d * c) *ᵥ ψ = r₁ + u *ᵥ (z *ᵥ r₂) + u *ᵥ r₃ := by
    simp only [r₁, r₂, r₃, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hL := bornWeight_add_three_le l₁ (u *ᵥ (x *ᵥ l₂)) (u *ᵥ l₃)
  have hR := bornWeight_add_three_le r₁ (u *ᵥ (z *ᵥ r₂)) (u *ᵥ r₃)
  rw [← hLeft, bornWeight_isometry u (hM 0 0), bornWeight_isometry x (hM 0 2),
    bornWeight_isometry u (hM 0 0)] at hL
  rw [← hRight, bornWeight_isometry u (hM 0 0), bornWeight_isometry z (hM 2 0),
    bornWeight_isometry u (hM 0 0)] at hR
  have hAdd : (a * b + u * d * c) *ᵥ ψ + (b * a - u * d * c) *ᵥ ψ = (a * b + b * a) *ᵥ ψ := by
    rw [← Matrix.add_mulVec]
    congr 1
    abel
  have h := bornWeight_add_le ((a * b + u * d * c) *ᵥ ψ) ((b * a - u * d * c) *ᵥ ψ)
  rw [hAdd] at h
  change bornWeight ((a * b + b * a) *ᵥ ψ) ≤
    8 * ((bornWeight l₁ + bornWeight l₂ + bornWeight l₃) + (bornWeight r₁ + bornWeight r₂ + bornWeight r₃))
  linarith

end

end QSampVerif
