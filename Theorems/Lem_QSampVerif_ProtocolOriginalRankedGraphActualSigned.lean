import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphActualHigh
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPhysicalSigned

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 13200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection HonestSourceEval RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolPreparationJobs protocolPreparationCoinSlots protocolScale
  protocolRosterPlansFromTape originalRankedGraphPlansFromExactCoins

private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

/-- At fixed original public tapes, only low native forest estimates
remain after charging the actual high graph event of each original
job against the two common incoming source references. -/
theorem originalRankedGraphActualSigned_centered {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    {P : Prover} {p : List MBQCCopyPlan} {cap start K : ℕ}
    (front prior Vfy : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option (O lam C)) (earlier : Str)
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (columns : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (marks : Finset (Fin K)) (cutoff d M distance : ℕ)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (leftFrame rightFrame : ℕ → Bool)
    (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ)
    (cell : ∀ x : OriginalRankedGraphCoins lam C,
      OriginalRankedGraphPairCell master A (O lam C) (originalRankedGraphPlansFromExactCoins lam C earlier x))
    (hLeft : ∀ x, ((cell x).arm false leftFrame).Valid front prior Vfy lam C decode marks η u)
    (hRight : ∀ x, ((cell x).arm true rightFrame).Valid front prior Vfy lam C decode marks η v) :
    let Ω := amplitudeDensity (aux *ᵥ η)
    let ml := refMass (liveReference (Live p) Ω) u.cipher
    let mr := refMass (liveReference (Live p) Ω) v.cipher
    let ideal (o : O lam C) := ((compiledTargetCircuit lam C).outputDist o : ℂ)
    let high (f : master.LiteralPhysicalPath) := ∃ j, originalRankedGraphMasterHigh master lam C j marks cutoff f = true
    let record (f : master.LiteralPhysicalPath) := master.onPath f.1 f.2.1 f.2.2
    let refL f := ({record f with frame := leftFrame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass columns u Ω
    let refR f := ({record f with frame := rightFrame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass columns v Ω
    let out (x : OriginalRankedGraphCoins lam C) (f : master.LiteralPhysicalPath) := (cell x).output leftFrame rightFrame aux f
    (∀ f, ¬ high f → acceptedL1 (centerAccepted ideal ((Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ •
      ∑ x : OriginalRankedGraphCoins lam C, out x f)) ≤
        4*16^d*nativeFactorizableError 0 M distance cutoff * Real.sqrt (refL f*refR f)) →
    acceptedL1 (centerAccepted ideal ((Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ •
      ∑ x : OriginalRankedGraphCoins lam C, ∑ f : master.LiteralPhysicalPath, out x f)) ≤
      4*16^d*nativeFactorizableError (protocolPreparationJobs lam C).length M distance cutoff * Real.sqrt (ml*mr) := by
  intro Ω ml mr ideal high record refL refR out hLow
  let compiled := compiledTargetCircuit lam C
  have hHigh := originalRankedGraphActualHigh_centered front prior Vfy P lam C decode earlier cap start master u v leftFrame rightFrame
    marks η hη aux cutoff 1 zero_le_one cell hLeft hRight compiled.outputDist compiled.outputDist_nonneg compiled.sum_outputDist
  refine originalRankedGraphSigned_fromPhysicalRows master columns lam C marks cutoff d M distance u v leftFrame rightFrame η aux out ?_ hLow
  simpa only [Complex.ofReal_one,one_smul,mul_one] using hHigh

end

end QSampVerif.HNTest.NativeMeasurement
