import Theorems.Lem_QSampVerif_SourceMinorityDecay
import Theorems.Lem_QSampVerif_NativeSourceStoppedMarkedMass

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.HNTest.NativeLabel

private theorem stoppedRemainder_le (gain lead tail err : ℝ) (hLead : 1 ≤ Real.exp lead) (hTail : tail ≤ 0)
    (hGain : 0 ≤ gain) (hErr : 0 ≤ err) (hMain : gain*Real.exp lead ≤ Real.exp tail) :
    gain*(Real.exp lead+err) ≤ Real.exp tail+err := by
  have hGain' : gain ≤ 1 := calc
    gain = gain*1 := (mul_one _).symm
    _ ≤ gain*Real.exp lead := mul_le_mul_of_nonneg_left hLead hGain
    _ ≤ Real.exp tail := hMain
    _ ≤ 1 := Real.exp_le_one_iff.mpr hTail
  rw [mul_add]
  exact add_le_add hMain (mul_le_of_le_one_left hErr hGain')

/-- The high-defect marking factor absorbs the full calibrated moment.
Its additive error carries through with coefficient at most one. -/
theorem nativeStoppedHigh_moment_le (K d : ℕ) (hd : 0 < d) (hdK : d ≤ K) (err : ℝ) (hErr : 0 ≤ err) :
    let r := (d : ℝ)/(2*K)
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let factor := r^d*(1-r)^(K-d)/(63 : ℝ)^d
    Real.exp (-s*d/2)/factor * (Real.exp ((101/100 : ℝ)*d)+err) ≤ Real.exp (-(264/100 : ℝ)*d)+err := by
  intro r s factor
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hdK' : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hR : 0 < r := div_pos hD (by positivity)
  have hR' : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hFactor : 0 < factor := by unfold factor; positivity [sub_pos.mpr hR']
  have he : r = ((d : ℝ)/K)/2 := by unfold r; field_simp
  have hSign := (stopped_high_defect_parameter_bound K d hd hdK 63 1 ((101/100 : ℝ)*d) (by norm_num) le_rfl).2.2
  have hSignal : ((63 : ℝ)^d * Real.exp (-s*d/2) / (r^d*(1-r)^(K-d))) * Real.exp ((101/100 : ℝ)*d) ≤
      Real.exp (-(264/100 : ℝ)*d) := by rw [he]; exact hSign.le
  have hFactorEq : Real.exp (-s*d/2)/factor = (63 : ℝ)^d*Real.exp (-s*d/2)/(r^d*(1-r)^(K-d)) := by
    unfold factor
    rw [div_div_eq_mul_div,mul_comm]
  exact stoppedRemainder_le _ _ _ err (Real.one_le_exp (by positivity)) (mul_nonpos_of_nonpos_of_nonneg (by norm_num : -(264/100 : ℝ) ≤ 0) (Nat.cast_nonneg _))
    (div_nonneg (Real.exp_pos _).le hFactor.le) hErr (by rw [hFactorEq]; exact hSignal)

/-- The relative Bell penalty for the many-minority source contribution
absorbs the same calibrated moment and additive error. -/
theorem nativeSourceMinority_moment_le (K d : ℕ) (hd : 0 < d) (hdK : d ≤ K) (err : ℝ) (hErr : 0 ≤ err) :
    let r := (d : ℝ)/(2*K)
    let α := (8-5*Real.sqrt 2)/2
    (24/25 : ℝ)^(α*(256*(d : ℝ)))*((1-r)^K)⁻¹ * (Real.exp ((101/100 : ℝ)*d)+err) ≤
      Real.exp (-(315/100 : ℝ)*d)+err := by
  intro r α
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hdK' : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hR : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hGain : 0 ≤ (24/25 : ℝ)^(α*(256*(d : ℝ)))*((1-r)^K)⁻¹ := by positivity [sub_pos.mpr hR]
  exact stoppedRemainder_le _ _ _ err (Real.one_le_exp (by positivity)) (mul_nonpos_of_nonpos_of_nonneg (by norm_num : -(315/100 : ℝ) ≤ 0) (Nat.cast_nonneg _))
    hGain hErr (sourceMinority_parameter_bound K d hd hdK _ le_rfl).le

end QSampVerif.HNTest.NativeLabel
