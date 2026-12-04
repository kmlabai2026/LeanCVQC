import Theorems.Lem_QSampVerif_NativeSourceFiniteMoment
import Theorems.Lem_QSampVerif_RSPMarkedMomentCalibration
import Theorems.Lem_QSampVerif_ProtocolPreparedKeepSeed

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical BigOperators

/-- The actual dyadic keep probability is strictly between zero and one
once the total keep-coin rounding error is at most one. -/
theorem rspKeepThreshold_mem_Ioo (C₀ K d bits : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K)
    (hRound : (rspAttemptCount C₀ K d : ℝ) * ((2 : ℝ)^bits)⁻¹ ≤ 1) :
    (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits ∈ Set.Ioo 0 1 := by
  obtain ⟨u,hu⟩ := rspChoosePreparation_exists_of_rounding C₀ K d bits hC hd hdK hRound
  have hThreshold : 0 < rspKeepThreshold C₀ K d bits := by
    have h := of_decide_eq_true hu
    exact Nat.zero_lt_of_lt h
  have hKeep : rspKeepProbability C₀ K d < 1 := by
    unfold rspKeepProbability
    have hden : 0 < rspKeepDenominator C₀ K d := pow_pos (rspCalibrationNumerator_pos C₀ K d hC hd hdK) _
    exact (div_lt_one (by exact_mod_cast hden)).2 (by
      exact_mod_cast rspKeepNumerator_lt_denominator C₀ K d hC (hd.trans_le hdK) hdK)
  exact ⟨div_pos (by exact_mod_cast hThreshold) (by positivity),
    ((rspKeepThreshold_error C₀ K d bits hC hd hdK).1.trans_lt hKeep)⟩

/-- Section 12's tilt at the actual rounded keep probability, once the
protocol scale dominates the absolute preparation-loss constant. -/
theorem rspMarkedMomentParameters (C₀ K d bits : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K)
    (hScale : canonicalPreparationConstant ≤ C₀) :
    let N := rspAttemptCount C₀ K d
    let δ := rspScoreTolerance C₀ K d
    let β : ℝ := d / K
    let r := (d : ℝ)/(2*K)
    let s := 2*Real.log (128*63/β)
    let tilt := (C₀ : ℝ)*(8192*63^2/β-β/2)
    let q := (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits
    let v := 2*q*tilt/(1-q)
    K ≤ N ∧ d ≤ N ∧ 0 < rspCalibrationNumerator C₀ K d ∧ q ∈ Set.Icc 0 1 ∧ r ∈ Set.Icc 0 1 ∧
      0 ≤ s ∧ 0 ≤ v ∧ v ≤ Real.log 2 ∧ r*canonicalPreparationConstant*(Real.exp s-1) ≤ tilt ∧
      (1-q)*v = 2*q*tilt ∧ v*δ*N+N*v^2/8 ≤ (101/100 : ℝ)*d := by
  intro N δ β r s tilt q v
  have hDen : 0 < rspKeepDenominator C₀ K d := pow_pos (rspCalibrationNumerator_pos C₀ K d hC hd hdK) _
  have hKeep : rspKeepProbability C₀ K d ≤ 1 :=
    (div_le_one (by exact_mod_cast hDen)).mpr (by exact_mod_cast rspKeepNumerator_le_denominator C₀ K d hC hdK)
  have hKn : K ≤ N := by
    have hN := (rspAttemptCount_honest_margins C₀ K d hC hd hdK).1
    have hOp := mul_le_mul_of_nonneg_left hKeep (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hNK : (K : ℝ) ≤ N := by linarith
    exact_mod_cast hNK
  have hr : r ∈ Set.Icc 0 1 := by
    refine ⟨by positivity,?_⟩
    have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
    have hdK' : (d : ℝ) ≤ K := by exact_mod_cast hdK
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨hq,hs,hv,hvLog,hTilt,hBalance,hLead⟩ := rspMarkedMomentCalibration C₀ K d bits hC hd hdK
  have hrEq : (d : ℝ)/(2*K) = β/2 := by unfold β; field_simp
  have hTiltEq : r*(C₀ : ℝ)*(Real.exp s-1) = tilt := by
    change ((d : ℝ)/(2*K))*(C₀ : ℝ)*(Real.exp s-1) = tilt
    rw [hrEq]
    exact hTilt
  have hExp : 0 ≤ Real.exp s-1 := sub_nonneg.mpr (Real.one_le_exp hs)
  have hCost := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hr.1) hExp).trans_eq hTiltEq
  exact ⟨hKn,hdK.trans hKn,rspCalibrationNumerator_pos C₀ K d hC hd hdK,hq,hr,hs,hv,hvLog,hCost,hBalance,hLead⟩

end QSampVerif.HNTest.NativeLabel
