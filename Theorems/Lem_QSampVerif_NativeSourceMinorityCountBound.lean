import Theorems.Lem_QSampVerif_NativeSourceRemainderScales

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1650000

namespace QSampVerif.HNTest.NativeLabel

open scoped BigOperators

/-- The relative Bell penalty and the marked moment scale cancel the
coefficient at every smaller mark count. Summing the disjoint count
events adds no count-dependent loss. -/
theorem nativeSourceMinority_countSum_le (K d : ℕ) (hd : 0 < d) (hdK : d ≤ K) (error : ℝ) (hError : 0 ≤ error)
    (M : Bool → ℕ → ℝ) (hM : ∀ b j, 0 ≤ M b j)
    (hTotal : ∀ b, (∑ j ∈ Finset.range d, M b j) ≤ Real.exp ((101/100 : ℝ)*d)+error)
    (value : ℕ → ℝ) :
    let r := (d : ℝ)/(2*K)
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let α := (8-5*Real.sqrt 2)/2
    (∀ j < d, |value j| ≤ (24/25 : ℝ)^(α*(256*(d : ℝ))-8*j) *
      (Real.exp (-s*j/2)/(r^j*(1-r)^(K-j)/(63 : ℝ)^j)) * Real.sqrt (M false j) * Real.sqrt (M true j)) →
    |∑ j ∈ Finset.range d, value j| ≤ Real.exp (-(315/100 : ℝ)*d)+error := by
  intro r s α hCount
  let q : ℝ := 24/25
  let t := α*(256*(d : ℝ))
  let factor := q^t*((1-r)^K)⁻¹
  let ratio := ((1-r)*(25/24 : ℝ)^8)/64
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hDK : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hr : 0 < r := div_pos hD (by positivity)
  have hrOne : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hComplement : 0 < 1-r := sub_pos.mpr hrOne
  have hBase : 0 < q := by unfold q; norm_num
  have hFactor : 0 ≤ factor := by unfold factor; positivity
  have hRatio : 0 ≤ ratio := by unfold ratio; positivity
  have hRatioOne : ratio ≤ 1 := sourceMinority_mark_ratio_le r hr.le
  have hRate : Real.exp (-s/2) = r/(64*63) := by
    have hb : 0 < (d : ℝ)/K := div_pos hD hK
    unfold s
    rw [show -(2*Real.log (128*63/((d : ℝ)/K)))/2 = -Real.log (128*63/((d : ℝ)/K)) by ring,
      Real.exp_neg,Real.exp_log (by positivity)]
    unfold r
    field_simp
    ring
  have hWeight (j : ℕ) (hj : j ≤ K) : q^(t-8*j) *
      (Real.exp (-s*j/2)/(r^j*(1-r)^(K-j)/(63 : ℝ)^j)) = factor*ratio^j := by
    have hExp : Real.exp (-s*j/2) = (r/(64*63))^j := by
      rw [show -s*(j : ℝ)/2 = j*(-s/2) by ring,Real.exp_nat_mul,hRate]
    have hLoss : q^(t-8*j) = q^t*((25/24 : ℝ)^8)^j := by
      rw [Real.rpow_sub hBase,show (8 : ℝ)*(j : ℝ) = ((8*j : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast,pow_mul,div_eq_mul_inv,← inv_pow,← inv_pow]
      rw [show q⁻¹ = (25/24 : ℝ) by unfold q; norm_num]
    have hKpow : (1-r)^(K-j)*(1-r)^j = (1-r)^K := by rw [← pow_add,Nat.sub_add_cancel hj]
    rw [hLoss,hExp]
    unfold factor ratio
    rw [← hKpow]
    simp only [div_pow,mul_pow]
    field_simp [hr.ne',hComplement.ne']
  have hTerm (j : ℕ) (hj : j ∈ Finset.range d) : |value j| ≤ factor * (Real.sqrt (M false j) * Real.sqrt (M true j)) := by
    have h := hCount j (Finset.mem_range.mp hj)
    change |value j| ≤ q^(t-8*j) * (Real.exp (-s*j/2)/(r^j*(1-r)^(K-j)/(63 : ℝ)^j)) * _ * _ at h
    rw [hWeight j ((Finset.mem_range.mp hj).le.trans hdK),mul_assoc,mul_assoc] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hFactor)
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hRatio hRatioOne)
  let B := Real.exp ((101/100 : ℝ)*d)+error
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ j ∈ Finset.range d, |value j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ factor * ∑ j ∈ Finset.range d, Real.sqrt (M false j) * Real.sqrt (M true j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hTerm
    _ ≤ factor * (Real.sqrt (∑ j ∈ Finset.range d, M false j) * Real.sqrt (∑ j ∈ Finset.range d, M true j)) :=
      mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ (hM false) (hM true)) hFactor
    _ ≤ factor*B := by
      apply mul_le_mul_of_nonneg_left _ hFactor
      rw [← Real.mul_self_sqrt hB]
      exact mul_le_mul (Real.sqrt_le_sqrt (hTotal false)) (Real.sqrt_le_sqrt (hTotal true)) (by positivity) (by positivity)
    _ ≤ _ := nativeSourceMinority_moment_le K d hd hdK error hError

end QSampVerif.HNTest.NativeLabel
