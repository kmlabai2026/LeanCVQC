import Theorems.Lem_QSampVerif_ProtocolMarkedMomentScale
import Mathlib.Data.Nat.Choose.Bounds

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical BigOperators

private theorem lowSourceGeometric_sum_le (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    (∑ j ∈ Finset.range d, x^j) ≤ (1+x)^d := by
  have hon : 1 ≤ 1+x := by linarith
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ',pow_succ]
    simp only [pow_zero,pow_succ',← Finset.mul_sum]
    have hP : 1 ≤ (1+x)^d := one_le_pow₀ hon
    have hMul := mul_le_mul_of_nonneg_left ih hx
    nlinarith only [hP,hMul]

/-- The sum of the absolute coefficients of all terms below a defect
cutoff has at most a linear-exponential base per marked source site. -/
theorem nativeSourceLowCoefficientSum_le (K d : ℕ) :
    (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, |∏ i : ↥T, sourceDefectCoefficient (f i)|) ≤ (1+63*(K : ℝ))^d := by
  have hFamily (T : Finset (Fin K)) : (∑ f : ↥T → SourceDefectFamily, |∏ i : ↥T, sourceDefectCoefficient (f i)|) = 63^T.card := by
    simp_rw [Finset.abs_prod]
    rw [← Fintype.prod_sum (fun (_ : ↥T) f => |sourceDefectCoefficient f|)]
    simp only [sourceDefectCoefficient_sum_abs,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  refine le_trans ?_ (lowSourceGeometric_sum_le (63*(K : ℝ)) (by positivity) d)
  apply Finset.sum_le_sum
  intro j hj
  have he : (∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, |∏ i : ↥T, sourceDefectCoefficient (f i)|) = (K.choose j : ℝ)*63^j := by
    simp_rw [hFamily]
    rw [Finset.sum_congr rfl (fun T h => by rw [(Finset.mem_powersetCard.mp h).2])]
    simp only [Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [he,mul_pow,mul_comm (63^j : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow K j) (by positivity)

/-- The original cubic tape precision absorbs rounding on all the
low-order coefficients, uniformly in the original source horizon. -/
theorem nativeSourceLowRoundingBudget_eventually (rate : ℝ) (hRate : 0 ≤ rate) :
    ∃ threshold : ℕ, ∀ μ K N : ℕ, threshold ≤ μ → 1 ≤ μ → K ≤ N → (N : ℝ) ≤ Real.exp (rate*μ) →
      2*(N : ℝ)*(1+63*(K : ℝ))^(8*μ) / (2 : ℝ)^protocolCoinPrecision μ ≤ Real.exp (-(μ : ℝ)) := by
  let A := 9*rate+513
  obtain ⟨threshold,hPrec⟩ := protocolCoinPrecision_weighted_error A 1 zero_le_one
  refine ⟨threshold,fun μ K N hμ hOne hKN hN => ?_⟩
  have hPos : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have hOneR : (1 : ℝ) ≤ μ := by exact_mod_cast hOne
  have hSq : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hOneR) hPos]
  have hExp : (1 : ℝ) ≤ Real.exp (rate*μ) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg hRate hPos)
  have hConst : (64 : ℝ) ≤ Real.exp (64*(μ : ℝ)) := by
    linarith only [hOneR,Real.add_one_le_exp (64*(μ : ℝ))]
  have hK : (K : ℝ) ≤ Real.exp (rate*μ) := (by exact_mod_cast hKN : (K : ℝ) ≤ N).trans hN
  have hBase : 1+63*(K : ℝ) ≤ Real.exp ((rate+64)*μ) := by
    rw [add_mul,Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hConst (Real.exp_nonneg _))
    linarith only [hK,hExp]
  have hPow : (1+63*(K : ℝ))^(8*μ) ≤ Real.exp ((8*rate+512)*(μ : ℝ)^2) := by
    refine (pow_le_pow_left₀ (by positivity) hBase _).trans ?_
    rw [← Real.exp_nat_mul]
    push_cast
    apply Real.exp_le_exp.mpr
    ring_nf
    rfl
  have hPrefix : 2*(N : ℝ) ≤ Real.exp ((rate+1)*(μ : ℝ)^2) := by
    have ht : (2 : ℝ) ≤ Real.exp μ := by linarith only [hOneR,Real.add_one_le_exp (μ : ℝ)]
    calc
      _ ≤ Real.exp μ * Real.exp (rate*μ) := mul_le_mul ht hN (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp ((rate+1)*μ) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSq (by positivity))
  have hTotal : 2*(N : ℝ)*(1+63*(K : ℝ))^(8*μ) ≤ Real.exp (A*(μ : ℝ)^2) := by
    refine (mul_le_mul hPrefix hPow (by positivity) (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    unfold A
    ring
  exact (div_le_div_of_nonneg_right hTotal (by positivity)).trans (by simpa only [one_mul] using hPrec μ hμ)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
