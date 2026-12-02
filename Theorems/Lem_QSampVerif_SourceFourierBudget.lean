import Theorems.Lem_QSampVerif_InstrumentFourier
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder

/-- The reference-mass normalization for Fourier coefficients controls the sum of
their square roots with a factor equal to the square root of the character count. -/
theorem instrumentFourier_sqrt_budget {G A B S : Type*} [AddCommGroup G] [Fintype G]
    [Fintype A] [Fintype B] [Fintype S] [DecidableEq A] [DecidableEq B]
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (hTrace : Ω.trace.re = 1)
    (K : S → G → Matrix B A ℂ) (hK : ∀ x, (∑ s, (K s x)ᴴ * K s x) ≤ 1) :
    (∑ χ : AddChar G ℂ, Real.sqrt (∑ s, refMass Ω (instrumentFourierCoeff (K s) χ))) ≤
      Real.sqrt (Fintype.card G : ℝ) := by
  let mass (χ : AddChar G ℂ) := ∑ s, refMass Ω (instrumentFourierCoeff (K s) χ)
  have hNonneg : ∀ χ, 0 ≤ mass χ := by
    intro χ
    apply Finset.sum_nonneg
    intro s _
    simpa only [refMass, Matrix.one_mul] using
      physicalCrossTerm_self_nonneg (1 : Matrix B B ℂ) Ω Matrix.PosSemidef.one hΩ (instrumentFourierCoeff (K s) χ)
  have hMass : (∑ χ, mass χ) ≤ 1 := by
    unfold mass
    rw [Finset.sum_comm]
    exact instrumentFourier_joint_budget Ω hΩ hTrace K hK
  have hCauchy := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (AddChar G ℂ))
    hNonneg (fun _ => zero_le_one (α := ℝ))
  simp only [Real.sqrt_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, AddChar.card_eq] at hCauchy
  exact hCauchy.trans (by
    simpa only [Real.sqrt_one, one_mul] using
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMass) (Real.sqrt_nonneg (Fintype.card G)))

private theorem sum_sq_pairs {I : Type*} [Fintype I] (x : I → ℝ) :
    (∑ i, x i) ^ 2 = ∑ i, ∑ j, x i * x j := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Refining the expansion by the conjugation sign introduces no additional
coefficient loss. The estimate also holds for additional finite refinements. -/
theorem preparationRefinement_square_le {I S : Type*} [Fintype I] [Fintype S]
    (w : S → I → ℝ) (hW : ∀ s i, 0 ≤ w s i) :
    (∑ s, (∑ i, Real.sqrt (w s i)) ^ 2) ≤
      (∑ i, Real.sqrt (∑ s, w s i)) ^ 2 := by
  simp_rw [sum_sq_pairs]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := S))]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Real.sum_sqrt_mul_sqrt_le Finset.univ (fun s => hW s i) (fun s => hW s j)

private theorem sqrt_power (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a ^ n) = Real.sqrt a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Real.sqrt_mul ha, ih, pow_succ']

/-- Section 13's complete sum over equatorial versus computational preparation
types. Each equatorial preparation introduces at most one two-term split. -/
theorem preparationTypeBudget_eq (j : ℕ) :
    (∑ e ∈ Finset.range (j + 1), (j.choose e : ℝ) * 2 ^ e * Real.sqrt ((8 : ℝ) ^ e * 2 ^ (j - e))) =
      (2 * Real.sqrt 8 + Real.sqrt 2) ^ j := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Real.sqrt_mul (by positivity), sqrt_power 8 (by norm_num), sqrt_power 2 (by norm_num), mul_pow]
  ring

theorem preparationTypeBudget_sq (j : ℕ) :
    (∑ e ∈ Finset.range (j + 1), (j.choose e : ℝ) * 2 ^ e * Real.sqrt ((8 : ℝ) ^ e * 2 ^ (j - e))) ^ 2 =
      (50 : ℝ) ^ j := by
  have hEight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hConst : (2 * Real.sqrt 8 + Real.sqrt 2) ^ 2 = 50 := by
    rw [hEight, show 2 * (2 * Real.sqrt 2) + Real.sqrt 2 = 5 * Real.sqrt 2 by ring,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [preparationTypeBudget_eq, ← pow_mul, mul_comm j 2, pow_mul, hConst]

/-- The actual prefactors of the low-defect expansion fit the conservative
coefficient budget used to choose the security parameters. -/
theorem preparationFullCoefficient_le (K d t : ℕ) :
    (2 : ℝ) ^ (t + 1) * (∑ j ∈ Finset.range d, (K.choose j : ℝ) * (2 ^ 9 * 2 * 50) ^ j) ≤
      (2 : ℝ) ^ (t + 1) * (∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2 ^ (60 * j)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) j

end QSampVerif
