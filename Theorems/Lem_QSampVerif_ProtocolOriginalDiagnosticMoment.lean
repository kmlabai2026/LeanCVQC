import Theorems.Lem_QSampVerif_ProtocolOriginalMarkedMoment
import Theorems.Lem_QSampVerif_NativeSourceDiagnosticAverage

set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 5900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped BigOperators Classical

private theorem diagnosticMoment_errorCoefficient_le (μ K N : ℕ) (A : ℝ)
    (hμ : 1 ≤ μ) (hA : 0 ≤ A) (hK : 8*μ ≤ K) (hKN : K ≤ N) (hN : (N : ℝ) ≤ Real.exp (A*μ)) :
    let d := 8*μ
    let s := 2 * Real.log (128 * 63 / ((d : ℝ) / K))
    Real.exp (s*d) * (N : ℝ) ≤ Real.exp ((16*(8064+A)+7*(A+1)+125)*(μ : ℝ)^2) := by
  intro d s
  let coeff := 2*((N : ℝ)+1)^7+2*N+121*K
  have hCoef : Real.exp (s*d) * coeff ≤ _ := markedMoment_errorCoefficient_le μ K N A hμ hA hK hKN hN
  have hCount : (N : ℝ) ≤ coeff := by
    unfold coeff
    have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith only [hN₀,show 0 ≤ 2*((N : ℝ)+1)^7+121*K by positivity]
  exact (mul_le_mul_of_nonneg_left hCount (Real.exp_nonneg _)).trans hCoef

/-- Use the exact mark, family and auxiliary-axis laws in the original
source moment. The remaining classical inputs keep their actual law. -/
theorem protocolOriginalDiagnosticMoment_eventually {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η)
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    (reference : Question 9) (right : Bool) (q : Polynomial ℕ) :
    ∃ lam₀ : ℕ, ∀ lam C tape, lam₀ ≤ lam →
      ∀ (P : Prover), P.size ≤ q.eval (lam+C.encode.length) →
      let μ := protocolScale lam C.encode.length
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let original := N*rspAttemptCoinWidth S p.security p.depth p.bits
      let s := 2*Real.log (128*63/((p.defect : ℝ)/K))
      ∀ (anchor : Fin N → Fin 9),
      sourceHistoryExactDiagnosticAverage (original := original) p.defect
        (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
          p.modes p.evalCode (V.msgBound x) anchor
          (fun c => if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted
            then Real.exp (s*c.failures.val) else 0)) ≤
        Real.exp ((101/100 : ℝ)*p.defect)+(4*(1+2*canonicalPreparationConstant)+3)*Real.exp (-(μ : ℝ)) := by
  obtain ⟨ν,hMoment⟩ := protocolOriginalMarkedMoment_eventually hS hη hSecure hV hFront reference right q
  obtain ⟨A,hA,hPublicClock⟩ := protocolSourceClock_exp hV hFront
  let E := 16*(8064+A)+7*(A+1)+125
  obtain ⟨τ,hTicket⟩ := protocolCoinPrecision_weighted_error E 1 zero_le_one
  let M := ⌈canonicalPreparationConstant⌉₊
  refine ⟨max ν (max τ M),?_⟩
  intro lam C tape hlam P hP μ x plans p K N original s anchor
  have hLamμ : lam ≤ μ := by unfold μ protocolScale; omega
  have hμ : 1 ≤ μ := by unfold μ protocolScale; omega
  have hν := (le_max_left ν _).trans hlam
  have hτ : τ ≤ μ := ((le_max_left τ M).trans (le_max_right ν _)).trans (hlam.trans hLamμ)
  have hM : M ≤ μ := ((le_max_right τ M).trans (le_max_right ν _)).trans (hlam.trans hLamμ)
  have hC₀ : 1 ≤ p.calibration := hμ
  have hDefect : 0 < p.defect := by change 0 < 8*μ; omega
  have hValid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  have hDK : p.defect ≤ K := hValid.2.2.1
  have hConstant : canonicalPreparationConstant ≤ p.calibration :=
    (Nat.le_ceil canonicalPreparationConstant).trans (by exact_mod_cast hM)
  have hPars := rspMarkedMomentParameters p.calibration K p.defect p.bits hC₀ hDefect hDK hConstant
  have hr : (p.defect : ℝ)/(2*K) ∈ Set.Icc 0 1 := hPars.2.2.2.2.1
  have hs : 0 ≤ s := hPars.2.2.2.2.2.1
  let pay (c : SourceCounters N K p.defect) :=
    if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted then Real.exp (s*c.failures.val) else 0
  let F := nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
    p.modes p.evalCode (V.msgBound x) anchor pay
  have hPay (c : SourceCounters N K p.defect) : pay c ∈ Set.Icc 0 (Real.exp (s*p.defect)) := by
    unfold pay
    split
    · have h := Nat.le_of_lt_succ c.failures.isLt
      exact ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hs)⟩
    · exact ⟨le_rfl,(Real.exp_pos _).le⟩
  have hF (a : NativeSourceHistoryInputs N K p.bits) : F a ∈ Set.Icc 0 (Real.exp (s*p.defect)) :=
    nativeSourceHistoryCounterPayoff_mem_Icc S reference right P p.calibration p.defect p.security p.depth p.modes
      p.evalCode (V.msgBound x) anchor a pay _ hPay
  have hDiag := nativeSourceHistoryCounterPayoff_diagnostic_congr (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
    p.modes p.evalCode (V.msgBound x) anchor pay
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  obtain ⟨hSide,hClock⟩ := protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo
  have hCounts : (protocolPreparationPublicSetup lam C).modes.length = K := by
    rw [(protocolPreparationPublicSetup_valid lam C).2.2.2.2,hSide]
    exact hValid.2.2.2.2.symm
  have hN := hPublicClock lam C
  rw [hCounts,hClock] at hN
  have hB : Real.exp (s*p.defect)*(N : ℝ) ≤ Real.exp (E*(μ : ℝ)^2) :=
    diagnosticMoment_errorCoefficient_le μ K N A hμ hA hN.1 hN.2.1 hN.2.2
  have hErr : Real.exp (s*p.defect)*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ Real.exp (-(μ : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hB (by positivity)).trans ?_
    have hPrecision : p.bits = protocolCoinPrecision μ := rfl
    rw [hPrecision]
    simpa only [one_mul,div_eq_mul_inv] using hTicket μ hτ
  let C₁ : ℝ := 4*(1+2*canonicalPreparationConstant)+2
  let signal := Real.exp ((101/100 : ℝ)*p.defect)
  let residual := Real.exp (-(μ : ℝ))
  have hOriginal : sourceHistoryExactAverage (original := original) p.defect F ≤ signal+C₁*residual :=
    hMoment lam C tape hν P hP anchor
  have hAxes : sourceHistoryExactDiagnosticAverage (original := original) p.defect F ≤
      sourceHistoryExactAverage (original := original) p.defect F + Real.exp (s*p.defect)*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ :=
    sourceHistoryExactDiagnosticAverage_le (original := original) p.defect _ hr F hF hDiag
  have hC : (4*(1+2*canonicalPreparationConstant)+3 : ℝ) = C₁+1 := by unfold C₁; ring
  change sourceHistoryExactDiagnosticAverage (original := original) p.defect F ≤
    signal+(4*(1+2*canonicalPreparationConstant)+3)*residual
  rw [hC]
  calc
    _ ≤ (signal+C₁*residual)+residual := hAxes.trans (add_le_add hOriginal hErr)
    _ = signal+(C₁*residual+1*residual) := by rw [one_mul,add_assoc]
    _ = _ := congrArg (signal + ·) (add_mul C₁ 1 residual).symm

end QSampVerif.HNTest.NativeMeasurement
