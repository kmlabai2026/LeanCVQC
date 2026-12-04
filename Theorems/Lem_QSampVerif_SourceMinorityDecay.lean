import Theorems.Lem_QSampVerif_StoppedDefect
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif

private theorem log_mark_complement (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1/2) :
    -Real.log (1-r) ≤ 2*r*Real.log 2 := by
  have hConc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1/2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 2*r by positivity) (show 0 ≤ 1-2*r by linarith)
    (show 2*r+(1-2*r) = 1 by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero] at hConc
  rw [show 2*r*(1/2)+(1-2*r)*1 = 1-r by ring,
    show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,Real.log_inv] at hConc
  linarith only [hConc]

private theorem minority_log_exponent_lt :
    (101/100 : ℝ) + Real.log 2 + 256*((8-5*Real.sqrt 2)/2)*Real.log (24/25) < -(315/100) := by
  have hLogLower : (2/49 : ℝ) ≤ Real.log (25/24) := by
    have h := Real.le_log_one_add_of_nonneg (show 0 ≤ (1/24 : ℝ) by norm_num)
    norm_num at h ⊢
    exact h
  have hSqrt : Real.sqrt 2 ≤ (1.414214 : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    nlinarith only [hs,Real.sqrt_nonneg 2,
      sq_nonneg (Real.sqrt 2 - 1.414214),
      mul_nonneg (Real.sqrt_nonneg 2) (show 0 ≤ (1.414214 : ℝ) by norm_num)]
  have hAlpha : (8-5*(1.414214 : ℝ))/2 ≤ (8-5*Real.sqrt 2)/2 := by linarith
  have hProd := mul_le_mul hAlpha hLogLower (by norm_num : (0 : ℝ) ≤ 2/49)
    (hAlpha.trans' (by norm_num : (0 : ℝ) ≤ (8-5*1.414214)/2))
  rw [show (24/25 : ℝ) = ((25/24 : ℝ))⁻¹ by norm_num,Real.log_inv]
  linarith only [Real.log_two_lt_d9,hProd]

/-- The majority-alignment remainder has the paper's negative linear
exponent with the actual degree-eight graph expansion constant. -/
theorem sourceMinority_parameter_bound (K d : ℕ) (hd : 0 < d) (hdK : d ≤ K) (H : ℝ)
    (hH : H ≤ (101/100 : ℝ)*d) :
    let α := (8-5*Real.sqrt 2)/2
    let r : ℝ := d / (2*K)
    (24/25 : ℝ) ^ (α*(256*(d : ℝ))) * ((1-r)^K)⁻¹ * Real.exp H <
      Real.exp (-(315/100 : ℝ)*d) := by
  intro α r
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hDK : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hr : 0 ≤ r := by unfold r; positivity
  have hrHalf : r ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < (2 : ℝ)*K)).mpr (by linarith)
  have hRound : (K : ℝ) * (2*r) = d := by unfold r; field_simp
  have hTail := mul_le_mul_of_nonneg_left (log_mark_complement r hr hrHalf) hK.le
  have hTail' : -(K : ℝ) * Real.log (1-r) ≤ d * Real.log 2 := by
    calc
      _ = (K : ℝ) * (-Real.log (1-r)) := by ring
      _ ≤ (K : ℝ) * (2*r*Real.log 2) := hTail
      _ = _ := by rw [← mul_assoc,hRound]
  have hPower : ((1-r)^K)⁻¹ = Real.exp (-(K : ℝ) * Real.log (1-r)) := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (sub_pos.mpr (by linarith : r < 1))]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 24/25),hPower,← Real.exp_add,← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  have hBase := mul_lt_mul_of_pos_right minority_log_exponent_lt hD
  change ((101/100 : ℝ) + Real.log 2 + 256*α*Real.log (24/25)) * d < _ at hBase
  nlinarith only [hBase,hTail',hH]

/-- The extra factor for exempting edges adjacent to defective sites
is dominated by the mark budget, even before summing mark counts. -/
theorem sourceMinority_mark_ratio_le (r : ℝ) (hr : 0 ≤ r) :
    ((1-r)*(25/24 : ℝ)^8)/64 ≤ 1 := by
  have hBase : (25/24 : ℝ)^8 ≤ 64 := by norm_num
  apply (div_le_one (by norm_num : (0 : ℝ) < 64)).mpr
  exact (mul_le_of_le_one_left (by positivity) (by linarith : 1-r ≤ 1)).trans hBase

end QSampVerif
