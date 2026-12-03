import Theorems.Lem_QSampVerif_ProtocolPreparationFrontComplete

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement

/-- The recorded dyadic keep choice has at least one true seed whenever
the total rounding error is at most one. The original expected keep
margin suffices, independent of the measured test scores. -/
theorem rspChoosePreparation_exists_of_rounding (C₀ K d bits : ℕ)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K)
    (hRound : (rspAttemptCount C₀ K d : ℝ) * ((2 : ℝ)^bits)⁻¹ ≤ 1) :
    ∃ u : Qubits bits, rspChoosePreparation C₀ K d u = true := by
  let N := rspAttemptCount C₀ K d
  let q := rspKeepProbability C₀ K d
  let δ := ((2 : ℝ)^bits)⁻¹
  have hWarm : (4 : ℝ)*K ≤ (N : ℝ)*q := (rspAttemptCount_honest_margins C₀ K d hC hd hdK).1
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hd.trans_le hdK
  have hN : (0 : ℝ) < N := by
    have hn : 0 < N := by
      by_contra! hh
      have he : N = 0 := Nat.eq_zero_of_le_zero hh
      simp only [he,Nat.cast_zero,zero_mul] at hWarm
      linarith
    exact_mod_cast hn
  have hThreshold : 0 < rspKeepThreshold C₀ K d bits := by
    by_contra! hz
    have he : rspKeepThreshold C₀ K d bits = 0 := Nat.eq_zero_of_le_zero hz
    have hSmall := (rspKeepThreshold_error C₀ K d bits hC hd hdK).2
    simp only [he,Nat.cast_zero,zero_div,sub_zero] at hSmall
    have hq : q < δ := hSmall
    have hTotal : (N : ℝ)*δ ≤ 1 := hRound
    linarith only [hWarm,hTotal,hK,mul_lt_mul_of_pos_left hq hN]
  let j : Fin (2^bits) := ⟨0,pow_pos (by decide) _⟩
  refine ⟨(bitsEquivFin bits).symm j,?_⟩
  unfold rspChoosePreparation
  rw [← bitsEquivFin_apply,Equiv.apply_symm_apply]
  exact decide_eq_true hThreshold

namespace NativeMeasurement

attribute [local irreducible] protocolScale

/-- The same concrete honest preparation error bound guarantees a true
dyadic keep seed for every reference tape of the original verifier. -/
theorem protocolPreparedKeepSeed (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan)
    (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C)
    (ε : ℝ) (hε : 0 ≤ ε) (hSmall : protocolPreparationError lam C ε ≤ 1) :
    let p := protocolPreparationFrontSetup source b lam C suffixCap plans
    ∃ u : Qubits p.bits, rspChoosePreparation p.calibration p.modes.length p.defect u = true := by
  intro p
  have hValid := protocolPreparationFrontSetup_valid source b lam C suffixCap plans
  let N := protocolPreparationPublicAttempts lam C
  let μ := protocolScale lam C.encode.length
  let δ := ((2 : ℝ)^protocolCoinPrecision μ)⁻¹
  have hLower : (N : ℝ)*δ ≤ protocolPreparationError lam C ε := by
    unfold protocolPreparationError
    change (N : ℝ)*δ ≤ Real.exp _ + Real.exp _ + (N : ℝ)*(ε+2*δ) + _
    have hExpansion : (N : ℝ)*δ ≤ N*(ε+2*δ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hδ : 0 ≤ δ := by positivity
      linarith
    exact hExpansion.trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hN : N = rspAttemptCount p.calibration p.modes.length p.defect :=
    (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap plans hGeo).2
  have hBits : p.bits = protocolCoinPrecision μ := rfl
  apply rspChoosePreparation_exists_of_rounding p.calibration p.modes.length p.defect p.bits
    hValid.1 hValid.2.1 hValid.2.2.1
  rw [hBits,← hN]
  exact hLower.trans hSmall

end NativeMeasurement

end QSampVerif.HNTest
