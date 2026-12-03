import Theorems.Lem_QSampVerif_SourceSwitchSecurity

set_option autoImplicit false

namespace QSampVerif

open scoped Classical

/-- The forward stopped comparison and reverse low comparison fit the
same CPA loss coefficient with the exact overhead for local phase
choices. -/
theorem sourceLocalCpaSwitch_combined_le (K d : ℕ) (η : ℝ) (hη : 0 ≤ η) (forward reverse : ℝ)
    (hForward : |forward| ≤
      (∑ j ∈ Finset.range d, (K.choose j : ℝ)*(j : ℝ)*(252 : ℝ)^(j-1)*(20*η)) +
      (K.choose d : ℝ)*(d : ℝ)*(252 : ℝ)^(d-1)*(20*η))
    (hReverse : |reverse| ≤
      ∑ j ∈ Finset.range d, (K.choose j : ℝ)*(j : ℝ)*(252 : ℝ)^(j-1)*(20*η)) :
    |forward|+|reverse| ≤ sourceCpaSwitchCoefficient K d*(4 : ℝ)^d*η := by
  let cost (j : ℕ) := (K.choose j : ℝ)*(j : ℝ)*(252 : ℝ)^(j-1)*(20*η)
  let old (j : ℕ) := (K.choose j : ℝ)*(j : ℝ)*(63 : ℝ)^(j-1)*640
  have hCount : |forward|+|reverse| ≤ 2*∑ j ∈ Finset.range (d+1), cost j := by
    rw [Finset.sum_range_succ]
    change |forward| ≤ (∑ j ∈ Finset.range d, cost j) + cost d at hForward
    change |reverse| ≤ ∑ j ∈ Finset.range d, cost j at hReverse
    have hCut : 0 ≤ cost d := by dsimp [cost]; positivity
    linarith
  refine hCount.trans ?_
  unfold sourceCpaSwitchCoefficient
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjd : j-1 ≤ d := by have h := Finset.mem_range.mp hj; omega
  have hPow : (4 : ℝ)^(j-1) ≤ (4 : ℝ)^d := pow_le_pow_right₀ (by norm_num) hjd
  have hOld : 0 ≤ (K.choose j : ℝ)*(j : ℝ)*(63 : ℝ)^(j-1) := by positivity
  change 2*cost j ≤ old j*(4 : ℝ)^d*η
  unfold cost old
  rw [show (252 : ℝ) = 63*4 by norm_num,mul_pow]
  calc
    _ = ((K.choose j : ℝ)*(j : ℝ)*(63 : ℝ)^(j-1))*40*(4 : ℝ)^(j-1)*η := by ring
    _ ≤ ((K.choose j : ℝ)*(j : ℝ)*(63 : ℝ)^(j-1))*40*(4 : ℝ)^d*η := by gcongr
    _ ≤ _ := by gcongr; norm_num

end QSampVerif
