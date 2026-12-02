import Mathlib

set_option autoImplicit false

namespace QSampVerif

/-- A request distribution dominated by `c` times the uniform law increases the average
failure probability by at most `c`, for any ensemble of quantum inputs and linear failure
functionals. This is the basis-change estimate of Section 12. -/
theorem changing_preparation_bases {ι W E : Type*} [Fintype ι] [Fintype W]
    [AddCommMonoid E] [Module ℝ E] (p : ι → ℝ) (ξ : ι → E)
    (failure : W → E →ₗ[ℝ] ℝ) (ν : ι → W → ℝ) (c : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hFailure : ∀ i w, 0 ≤ failure w (ξ i))
    (hDominate : ∀ i w, ν i w ≤ c / (Fintype.card W : ℝ)) :
    (∑ i, ∑ w, p i * ν i w * failure w (ξ i)) ≤
      c * ((Fintype.card W : ℝ)⁻¹ * ∑ w, failure w (∑ i, p i • ξ i)) := by
  calc
    _ ≤ ∑ i, ∑ w, p i * (c / (Fintype.card W : ℝ)) * failure w (ξ i) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro w _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDominate i w) (hp i)) (hFailure i w)
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_right_comm (p _) (c / (Fintype.card W : ℝ)), mul_comm (_ * _) (c / _),
        ← Finset.mul_sum]
      rw [div_eq_mul_inv, mul_assoc]

/-- Convert the uniform self-test error bound to the affine drift bound used after the basis
change. For the protocol, use the domination factor `c = 5`. -/
theorem source_failure_drift (f fUniform c C C₀ w ω η ηHN : ℝ)
    (hc₀ : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hC : c * C ≤ C₀) (hη : 0 ≤ η)
    (hDominate : f ≤ c * fUniform) (hScore : w ≤ ω + η)
    (hUniform : fUniform ≤ C * max (ω - w) 0 + η)
    (hSlack : (C₀ + c) * η ≤ ηHN) : f ≤ C₀ * (ω - w) + ηHN := by
  have hFailure := hDominate.trans (mul_le_mul_of_nonneg_left hUniform hc₀)
  by_cases hNonneg : 0 ≤ ω - w
  · rw [max_eq_left hNonneg] at hFailure
    have hSlope := mul_le_mul_of_nonneg_right hC hNonneg
    nlinarith [mul_nonneg hC₀ hη]
  · rw [max_eq_right (le_of_not_ge hNonneg), mul_zero, zero_add] at hFailure
    have hSlope := mul_le_mul_of_nonneg_left (show -η ≤ ω - w by linarith) hC₀
    nlinarith

/-- Repeating a prefix simulation `R` times produces a common counter event except with
probability at most `ζ`, once `R` is at least `log(1/ζ) / γ`. -/
theorem source_repetition_failure (p γ ζ : ℝ) (R : ℕ)
    (hγ : 0 < γ) (hp₁ : p ≤ 1) (hγp : γ ≤ p) (hζ : 0 < ζ)
    (hR : Real.log (1 / ζ) / γ ≤ R) : (1 - p) ^ R ≤ ζ := by
  have hp : 0 ≤ p := hγ.le.trans hγp
  calc
    _ ≤ Real.exp (-p) ^ R := pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (by
      linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (-(p * R)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(Real.log (1 / ζ))) := by
      apply Real.exp_le_exp.mpr
      have hγR := (div_le_iff₀ hγ).mp hR
      have hPR := mul_le_mul_of_nonneg_right hγp (Nat.cast_nonneg (α := ℝ) R)
      linarith
    _ = ζ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end QSampVerif
