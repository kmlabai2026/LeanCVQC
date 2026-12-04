import Theorems.Lem_QSampVerif_RSPAttemptParameters
import Theorems.Lem_QSampVerif_WeightedSourceMoment
import Theorems.Lem_QSampVerif_StoppedDefect

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

private theorem rspAttemptCount_eq_ceil (C₀ K d : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    rspAttemptCount C₀ K d = ⌈4 * (K : ℝ) / rspKeepProbability C₀ K d⌉₊ := by
  let D := rspKeepDenominator C₀ K d
  have hD : (0 : ℝ) < D := by
    exact_mod_cast (pow_pos (rspCalibrationNumerator_pos C₀ K d hC hd hdK) 2)
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hd3 : 0 < d^3 := pow_pos hd _
  have hdR : (0 : ℝ) < (d^3 : ℕ) := by exact_mod_cast hd3
  have hRatio : 4 * (K : ℝ) / rspKeepProbability C₀ K d =
      ((4 * D : ℕ) : ℝ) / ((d^3 : ℕ) : ℝ) := by
    change 4 * (K : ℝ) / (((K * d^3 : ℕ) : ℝ) / D) = _
    rw [Nat.cast_mul,div_div_eq_mul_div]
    push_cast at hdR ⊢
    field_simp [hK.ne',hD.ne',hdR.ne']
  rw [hRatio]
  change (4 * D) ⌈/⌉ d^3 = ⌈((4 * D : ℕ) : ℝ) / ((d^3 : ℕ) : ℝ)⌉₊
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_smul (α := ℕ) (β := ℕ) hd3).2
    have h := (div_le_iff₀ hdR).mp (Nat.le_ceil (((4 * D : ℕ) : ℝ) / ((d^3 : ℕ) : ℝ)))
    change 4 * D ≤ d^3 * ⌈((4 * D : ℕ) : ℝ) / ((d^3 : ℕ) : ℝ)⌉₊
    exact_mod_cast (h.trans_eq (mul_comm _ _))
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hdR).mpr
    have h : 4 * D ≤ d^3 * ((4 * D) ⌈/⌉ d^3) :=
      (ceilDiv_le_iff_le_smul (α := ℕ) (β := ℕ) hd3).mp le_rfl
    exact_mod_cast (h.trans_eq (Nat.mul_comm _ _))

/-- The verifier uses a downward-rounded keep probability. Choosing
the exponential tilt for that physical probability preserves the
paper's moment exponent and the exact tilt balance. -/
theorem rspMarkedMomentCalibration (C₀ K d bits : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    let β : ℝ := d / K
    let r := β / 2
    let s := 2 * Real.log (128 * 63 / β)
    let L := (C₀ : ℝ) * (8192 * 63^2 / β - β / 2)
    let u := (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits
    let v := 2 * u * L / (1-u)
    let δ := rspScoreTolerance C₀ K d
    let N : ℝ := rspAttemptCount C₀ K d
    u ∈ Set.Icc 0 1 ∧ 0 ≤ s ∧ 0 ≤ v ∧ v ≤ Real.log 2 ∧
      r * C₀ * (Real.exp s - 1) = L ∧ (1-u)*v = 2*u*L ∧
      v*δ*N + N*v^2/8 ≤ (101 / 100 : ℝ)*d := by
  intro β r s L u v δ N
  let q := rspKeepProbability C₀ K d
  let vExact := 2 * q * L / (1-q)
  have hCr : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC
  have hC63 : (1 : ℝ) ≤ 63 := by norm_num
  have hParams := rspAttemptParameters_exact C₀ K d hC hd hdK
  have hScale : (rspCalibrationScale : ℝ) = 8192 * 63^2 := by norm_num [rspCalibrationScale]
  have hQ : q = β / (4*L^2) := by simpa only [q,β,L,hScale] using hParams.2.1
  have hδ : δ = β / (16*L) := by simpa only [δ,β,L,hScale] using hParams.2.2
  have hN : rspAttemptCount C₀ K d = ⌈4 * (K : ℝ) / q⌉₊ := rspAttemptCount_eq_ceil C₀ K d hC hd hdK
  have hUQ : u ≤ q := (rspKeepThreshold_error C₀ K d bits hC hd hdK).1
  have hU : 0 ≤ u := by unfold u; positivity
  have hExact := sourceMoment_parameter_bounds K d hd hdK C₀ 63 hCr hC63
  change 0 < β / (4*L^2) ∧ β / (4*L^2) ≤ ((2 : ℝ)^26)⁻¹ ∧
    0 ≤ 2 * (β / (4*L^2)) * L / (1-β / (4*L^2)) ∧ _ at hExact
  rw [← hQ] at hExact
  obtain ⟨_hQPos,hQSmall,_hVExact,hVSmall,hVLog,hExponent⟩ := hExact
  have hQOne : q < 1 := hQSmall.trans_lt (by norm_num)
  have hUOne : u < 1 := hUQ.trans_lt hQOne
  have hBeta : 0 < β := div_pos (by exact_mod_cast hd) (by exact_mod_cast hd.trans_le hdK)
  have hBetaOne : β ≤ 1 := (div_le_one (by exact_mod_cast hd.trans_le hdK)).mpr (by exact_mod_cast hdK)
  have hL : 0 ≤ L := by
    have hLarge : (8192 : ℝ) ≤ 8192 * 63^2 / β := (le_div_iff₀ hBeta).mpr (by nlinarith only [hBetaOne])
    have hInterior : 0 ≤ (8192 : ℝ) * 63^2 / β - β/2 := by linarith only [hLarge,hBetaOne]
    exact mul_nonneg (Nat.cast_nonneg _) hInterior
  have hV : 0 ≤ v := div_nonneg (by positivity) (sub_nonneg.mpr hUOne.le)
  have hVLe : v ≤ vExact := by
    unfold v vExact
    apply div_le_div₀ (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUQ (by norm_num)) hL
    · exact sub_pos.mpr hQOne
    · exact sub_le_sub_left hUQ 1
  have hTilt := stopped_high_defect_parameter_bound K d hd hdK 63 C₀ 0 hC63
    (by positivity : (0 : ℝ) ≤ (101 / 100 : ℝ) * d)
  have hBalance : (1-u)*v = 2*u*L := by
    unfold v
    field_simp [ne_of_gt (sub_pos.mpr hUOne)]
  refine ⟨⟨hU,hUOne.le⟩,hTilt.1,hV,hVLe.trans hVLog,hTilt.2.1,hBalance,?_⟩
  have hδPos : 0 ≤ δ := by unfold δ rspScoreTolerance; positivity
  have hNPos : 0 ≤ N := Nat.cast_nonneg _
  have hMono := add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVLe hδPos) hNPos)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV hVLe 2) hNPos) (by norm_num : (0 : ℝ) ≤ 8))
  apply hMono.trans
  change vExact * δ * (rspAttemptCount C₀ K d : ℝ) +
    (rspAttemptCount C₀ K d : ℝ) * vExact^2 / 8 ≤ _
  rwa [hN,hδ]

end QSampVerif.HNTest
