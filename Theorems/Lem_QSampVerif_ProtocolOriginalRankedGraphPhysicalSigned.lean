import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowAggregate
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSignedCentered

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 12800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection HonestSourceEval RealCompilerLayout
open scoped Classical Matrix

noncomputable section

private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev J (lam : ℕ) (C : TargetCircuit) := (protocolPreparationJobs lam C).length

/-- The full signed original graph at fixed public tapes is centered
by the original high-bank and low-forest estimates on the exact
physical rows. Both estimates pay from the original source rectangles. -/
theorem originalRankedGraphSigned_fromPhysicalRows {S : Type*} [Fintype S] [DecidableEq S]
    {P : Prover} {p : List MBQCCopyPlan} {cap start K : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (columns : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (lam : ℕ) (C : TargetCircuit) (marks : Finset (Fin K)) (cutoff d M distance : ℕ)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (leftFrame rightFrame : ℕ → Bool) (η : S → ℂ) (aux : Matrix S S ℂ)
    (out : OriginalRankedGraphCoins lam C → master.LiteralPhysicalPath → O lam C → ℂ) :
    let Ω := amplitudeDensity (aux *ᵥ η)
    let ml := refMass (liveReference (Live p) Ω) u.cipher
    let mr := refMass (liveReference (Live p) Ω) v.cipher
    let ideal (o : O lam C) := ((compiledTargetCircuit lam C).outputDist o : ℂ)
    let high (f : master.LiteralPhysicalPath) := ∃ j, originalRankedGraphMasterHigh master lam C j marks cutoff f = true
    let record (f : master.LiteralPhysicalPath) := master.onPath f.1 f.2.1 f.2.2
    let refL f := ({record f with frame := leftFrame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass columns u Ω
    let refR f := ({record f with frame := rightFrame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass columns v Ω
    let errorLow := 4*16^d*nativeFactorizableError 0 M distance cutoff
    (acceptedL1 (centerAccepted ideal ((Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ •
      ∑ x : OriginalRankedGraphCoins lam C, ∑ f : master.LiteralPhysicalPath, if high f then out x f else 0)) ≤
      2*((J lam C : ℝ)*Real.exp (-(cutoff : ℝ)/16))*Real.sqrt (ml*mr)) →
    (∀ f, ¬ high f → acceptedL1 (centerAccepted ideal ((Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ •
      ∑ x : OriginalRankedGraphCoins lam C, out x f)) ≤ errorLow * Real.sqrt (refL f*refR f)) →
    acceptedL1 (centerAccepted ideal ((Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ •
      ∑ x : OriginalRankedGraphCoins lam C, ∑ f : master.LiteralPhysicalPath, out x f)) ≤
        4*16^d*nativeFactorizableError (J lam C) M distance cutoff*Real.sqrt (ml*mr) := by
  intro Ω ml mr ideal high record refL refR errorLow hHigh hLow
  let mark (j : Fin (J lam C)) (_ : OriginalRankedGraphCoins lam C) (f : master.LiteralPhysicalPath) :=
    originalRankedGraphMasterHigh master lam C j marks cutoff f
  have hFlag (x : OriginalRankedGraphCoins lam C) (f : master.LiteralPhysicalPath) :
      originalRankedGraphPositiveHigh mark x f = decide (high f) := rfl
  have hErr : 0 ≤ errorLow := by unfold errorLow nativeFactorizableError; positivity
  have hLocal (f : master.LiteralPhysicalPath) : acceptedL1 (centerAccepted ideal ((Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ •
      ∑ x : OriginalRankedGraphCoins lam C, if high f then 0 else out x f)) ≤ errorLow * Real.sqrt (refL f*refR f) := by
    by_cases h : high f
    · simp only [if_pos h,Finset.sum_const_zero,smul_zero,map_zero,acceptedL1,Pi.zero_apply,norm_zero]
      positivity
    · simpa only [if_neg h] using hLow f h
  have hLowBound := originalRankedGraphLow_fromPhysicalRows master columns lam C marks cutoff u v leftFrame rightFrame η aux
    out ideal errorLow hErr 1 zero_le_one hLocal
  simp only [Complex.ofReal_one,one_smul,mul_one] at hLowBound
  have hHighBound : acceptedL1 (centerAccepted ideal (originalRankedGraphPositiveMean lam C out (fun _ => 1)
      (originalRankedGraphPositiveHigh mark))) ≤ 2*((2*J lam C*Real.exp (-(cutoff : ℝ)/16))*Real.sqrt (ml*mr)) := by
    have hPos : 0 ≤ ((J lam C : ℝ)*Real.exp (-(cutoff : ℝ)/16))*Real.sqrt (ml*mr) := by positivity
    have hConverted : acceptedL1 (centerAccepted ideal (originalRankedGraphPositiveMean lam C out (fun _ => 1)
        (originalRankedGraphPositiveHigh mark))) ≤ 2*((J lam C : ℝ)*Real.exp (-(cutoff : ℝ)/16))*Real.sqrt (ml*mr) := by
      simpa only [originalRankedGraphPositiveMean,hFlag,decide_eq_true_eq,Complex.ofReal_one,one_smul] using hHigh
    exact hConverted.trans (by linarith only [hPos])
  have hLowExact : acceptedL1 (centerAccepted ideal (originalRankedGraphPositiveMean lam C out (fun _ => 1)
      (fun x f => !originalRankedGraphPositiveHigh mark x f))) ≤ errorLow * Real.sqrt (ml*mr) := by
    have hRow (x : OriginalRankedGraphCoins lam C) (f : master.LiteralPhysicalPath) :
        (if !originalRankedGraphPositiveHigh mark x f then out x f else 0) = (if high f then 0 else out x f) := by
      rw [hFlag]
      by_cases h : high f
      · simp only [decide_eq_true h,Bool.not_true,Bool.false_eq_true,if_false,if_pos h]
      · simp only [decide_eq_false h,Bool.not_false,if_true,if_neg h]
    simpa only [originalRankedGraphPositiveMean,Complex.ofReal_one,one_smul,hRow] using hLowBound
  have h := originalRankedGraphSigned_centered lam C out (fun _ => 1) mark d (J lam C) M distance cutoff ml mr hHighBound hLowExact
  simpa only [originalRankedGraphPositiveMean,Complex.ofReal_one,one_smul,if_true] using h

end

end QSampVerif.HNTest.NativeMeasurement
