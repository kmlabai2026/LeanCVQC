import Theorems.Lem_QSampVerif_SecurityParameters
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

namespace QSampVerif

/-- Ticket bits for a real compilation with total variation accuracy at most `2^(-lam)`. -/
def realCompilerTicketBits (lam g : ℕ) : ℕ :=
  2 * (lam + Nat.clog 2 (g + 1) + 5)

theorem realCompilerTicketBits_pos (lam g : ℕ) : 1 ≤ realCompilerTicketBits lam g := by
  unfold realCompilerTicketBits
  omega

/-- The initialized H/CCZ approximation error for one T gate is at most
`sqrt(240 / 2^bits)`. The sum of at most `g` such errors fits the target precision
with a number of ticket bits linear in `lam + log(g+1)`. -/
theorem realCompilerTicketBits_error (lam g : ℕ) :
    (g : ℝ) * Real.sqrt (240 / (2 : ℝ) ^ realCompilerTicketBits lam g) ≤ ((2 : ℝ) ^ lam)⁻¹ := by
  let k := Nat.clog 2 (g + 1)
  let w := lam + k + 5
  have hWidth : realCompilerTicketBits lam g = w + w := by
    simp only [realCompilerTicketBits, w, k, two_mul]
  have hg : (g : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.le_succ g).trans (Nat.le_pow_clog (by decide) (g + 1))
  have hPer : Real.sqrt (240 / (2 : ℝ) ^ realCompilerTicketBits lam g) ≤ 32 / (2 : ℝ) ^ w := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [hWidth, pow_add, div_pow]
    ring_nf
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  calc
    _ ≤ (g : ℝ) * (32 / (2 : ℝ) ^ w) := mul_le_mul_of_nonneg_left hPer (by positivity)
    _ ≤ (2 : ℝ) ^ k * (32 / (2 : ℝ) ^ w) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by
      dsimp [w]
      rw [pow_add, pow_add]
      norm_num
      field_simp

/-- Doubling the binary accuracy exponent fits the exponential budget used in Section 14. -/
theorem realCompilerTicketBits_protocol_error (μ g : ℕ) :
    (g : ℝ) * Real.sqrt (240 / (2 : ℝ) ^ realCompilerTicketBits (2 * μ) g) ≤ Real.exp (-(μ : ℝ)) := by
  refine (realCompilerTicketBits_error (2 * μ) g).trans ?_
  rw [pow_mul, Real.exp_neg, show Real.exp (μ : ℝ) = Real.exp 1 ^ μ by
    simpa only [mul_one] using Real.exp_nat_mul 1 μ]
  have hBase : Real.exp 1 ≤ (2 : ℝ) ^ 2 := Real.exp_one_lt_three.le.trans (by norm_num)
  have hPow : Real.exp 1 ^ μ ≤ ((2 : ℝ) ^ 2) ^ μ := pow_le_pow_left₀ (Real.exp_pos _).le hBase _
  exact inv_anti₀ (by positivity) hPow

end QSampVerif
