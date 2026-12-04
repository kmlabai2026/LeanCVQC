import Theorems.Lem_QSampVerif_NativeSourceHistoryCalibratedMoment
import Theorems.Lem_QSampVerif_NativeSourceHistoryExactTickets
import Theorems.Lem_QSampVerif_ProtocolMarkedCompilerScale

set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 6200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped BigOperators Classical

/-- The original verifier's whole-clock marked moment under the paper's
exact independent mark and family law. The one correction includes the
finite dyadic tickets and the common QFHE estimation loss. -/
theorem protocolOriginalMarkedMoment_eventually {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} {V : ClassicalVerifier}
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
      sourceHistoryExactAverage (original := original) p.defect
        (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
          p.modes p.evalCode (V.msgBound x) anchor
          (fun c => if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted
            then Real.exp (s*c.failures.val) else 0)) ≤
        Real.exp ((101/100 : ℝ)*p.defect)+(4*(1+2*canonicalPreparationConstant)+2)*Real.exp (-(μ : ℝ)) := by
  obtain ⟨A,hA,hBound⟩ := protocolMarkedCompiler_scale hV hFront q
  obtain ⟨E,hE,ν,hResidual⟩ := protocolMarkedMoment_residual_eventually hV hFront (fun μ => (hη μ).le) hSecure 0 0 le_rfl
  have hWin := nativeRecordedSourceMoment_of_approximate_prefix_mixture_powerSecurity hS hη hSecure
  obtain ⟨τ,hMoment⟩ := nativeSourceHistoryCalibratedMoment hS hWin reference right A (E+1) hA (by positivity)
  obtain ⟨ζ,hRound⟩ := protocolCoinPrecision_weighted_error A 1 zero_le_one
  let M := ⌈canonicalPreparationConstant⌉₊
  refine ⟨max ν (max τ (max ζ M)),?_⟩
  intro lam C tape hlam P hP μ x plans p K N original s anchor
  have hLamμ : lam ≤ μ := by unfold μ protocolScale; omega
  have hμ₁ : 1 ≤ μ := by unfold μ protocolScale; omega
  have hτ : τ ≤ μ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hlam.trans hLamμ)
  have hζ : ζ ≤ μ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hlam.trans hLamμ)
  have hM : M ≤ μ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hlam.trans hLamμ)
  have hν := (le_max_left ν _).trans hlam
  have hC₀ : 1 ≤ p.calibration := hμ₁
  have hDefect : 0 < p.defect := by change 0 < 8*μ; omega
  have hValid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  have hDK : p.defect ≤ K := hValid.2.2.1
  have hConstant : canonicalPreparationConstant ≤ p.calibration :=
    (Nat.le_ceil canonicalPreparationConstant).trans (by exact_mod_cast hM)
  obtain ⟨hN,hR⟩ := hBound lam C tape P hP
  have hBitWidth : p.bits = protocolCoinPrecision μ := rfl
  have hDepth : p.defect = 8*μ := rfl
  have hRnd : (N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ 1 := by
    rw [hBitWidth]
    have h1 : (N : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) := hN
    have h2 := hRound μ hζ
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    exact (by simpa only [one_mul,div_eq_mul_inv] using h2 :
      Real.exp (A*(μ : ℝ)^2)*((2 : ℝ)^protocolCoinPrecision μ)⁻¹ ≤ Real.exp (-(μ : ℝ))).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
  obtain ⟨hTest,hSecond,hPrep⟩ := protocolScheduledSource_report_fit hFront lam C tape
  have hRounded := hMoment μ hτ V P x p.evalCode p.calibration p.defect p.depth p.bits p.modes anchor hμ₁ hC₀ hDefect hDK
    hConstant hRnd hR hTest hSecond hPrep
  let pay (c : SourceCounters N K p.defect) :=
    if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted then Real.exp (s*c.failures.val) else 0
  let F := nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
    p.modes p.evalCode (V.msgBound x) anchor pay
  have hPars := rspMarkedMomentParameters p.calibration K p.defect p.bits hC₀ hDefect hDK hConstant
  have hr : (p.defect : ℝ)/(2*K) ∈ Set.Icc 0 1 := hPars.2.2.2.2.1
  have hs : 0 ≤ s := hPars.2.2.2.2.2.1
  have hPay (c : SourceCounters N K p.defect) : pay c ∈ Set.Icc 0 (Real.exp (s*p.defect)) := by
    unfold pay
    split
    · have h := Nat.le_of_lt_succ c.failures.isLt
      exact ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hs)⟩
    · exact ⟨le_rfl,(Real.exp_pos _).le⟩
  have hF (a : NativeSourceHistoryInputs N K p.bits) : F a ∈ Set.Icc 0 (Real.exp (s*p.defect)) :=
    nativeSourceHistoryCounterPayoff_mem_Icc S reference right P p.calibration p.defect p.security p.depth p.modes
      p.evalCode (V.msgBound x) anchor a pay _ hPay
  have hExact := sourceHistoryExactAverage_le (original := original) p.defect (Real.exp (s*p.defect)) hr F hF
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  obtain ⟨hSide,hClock⟩ := protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo
  have hCounts : (protocolPreparationPublicSetup lam C).modes.length = K := by
    rw [(protocolPreparationPublicSetup_valid lam C).2.2.2.2,hSide]
    exact hValid.2.2.2.2.symm
  let γ := Real.exp (-((E+1)*(μ : ℝ)^2))
  let ticket := ((2 : ℝ)^p.bits)⁻¹
  let ε := physicalDriftSlack p.bits (η μ) γ
  have hErr := hResidual lam C hν 0 le_rfl (by simp)
  rw [hCounts,hClock] at hErr
  have hCombined : Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε+121*K*ticket) ≤
      (4*(1+2*canonicalPreparationConstant)+2)*Real.exp (-(μ : ℝ)) := by
    dsimp only [s,ε,γ,ticket]
    rw [hDepth,hBitWidth]
    simpa only [mul_zero,add_zero] using hErr
  have hPhysical : sourceHistoryAverage (original := original) p.defect F ≤
      Real.exp ((101/100 : ℝ)*p.defect)+Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε) := by
    push_cast at hRounded
    exact hRounded
  change sourceHistoryExactAverage (original := original) p.defect F ≤ _
  refine hExact.trans ((add_le_add hPhysical le_rfl).trans ?_)
  push_cast
  rw [div_eq_mul_inv]
  change Real.exp ((101/100 : ℝ)*p.defect)+Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε)+
      Real.exp (s*p.defect)*((K : ℝ)*121*ticket) ≤ _
  have he : Real.exp ((101/100 : ℝ)*p.defect)+Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε)+
      Real.exp (s*p.defect)*((K : ℝ)*121*ticket) =
      Real.exp ((101/100 : ℝ)*p.defect)+Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε+121*K*ticket) := by ring
  rw [he]
  exact add_le_add le_rfl hCombined

end QSampVerif.HNTest.NativeMeasurement
