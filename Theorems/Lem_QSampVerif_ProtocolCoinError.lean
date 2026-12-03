import Theorems.Lem_QSampVerif_ProtocolFrontParameters
import Theorems.Lem_QSampVerif_StoppedDefect

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

/-- The actual tape precision absorbs a factor with quadratic exponent in
the security scale and any fixed multiplicative bound. This includes the
weighted approximation of the marked-source law. -/
theorem protocolCoinPrecision_weighted_error (A C : ℝ) (hC : 0 ≤ C) :
    ∃ threshold : ℕ, ∀ μ : ℕ, threshold ≤ μ →
      C * Real.exp (A*(μ : ℝ)^2) / (2 : ℝ)^protocolCoinPrecision μ ≤ Real.exp (-(μ : ℝ)) := by
  obtain ⟨threshold,ht⟩ := cubic_decay_le_exp A C hC
  refine ⟨threshold,fun μ hμ => ?_⟩
  have hBits : (μ : ℝ)^3 ≤ (protocolCoinPrecision μ : ℝ) := by
    exact_mod_cast (Nat.le_succ (μ^3))
  have hLog : (1/16 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hDen : Real.exp ((μ : ℝ)^3/16) ≤ (2 : ℝ)^protocolCoinPrecision μ := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    exact mul_le_mul hBits (by simpa using hLog) (by norm_num) (Nat.cast_nonneg _)
  calc
    _ ≤ C * Real.exp (A*(μ : ℝ)^2) / Real.exp ((μ : ℝ)^3/16) :=
      div_le_div_of_nonneg_left (mul_nonneg hC (Real.exp_nonneg _)) (Real.exp_pos _) hDen
    _ = C * Real.exp (A*(μ : ℝ)^2 - (μ : ℝ)^3/16) := by rw [Real.exp_sub,mul_div_assoc]
    _ ≤ _ := ht μ hμ

end QSampVerif.HNTest.NativeMeasurement
