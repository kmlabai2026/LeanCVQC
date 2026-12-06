import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphActualFiber
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFrameMean
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedTraceReference

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows

/-- Sum the low graph/forest estimate over the exact physical edge,
Pauli, and terminal records while preserving the two incoming graph
references at the original public frames. -/
theorem originalRankedGraphLow_fromPhysicalRows {O S : Type*} [Fintype O] [Fintype S] [DecidableEq S]
    {P : Prover} {p : List MBQCCopyPlan} {cap start K : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (columns : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (lam : ℕ) (C : TargetCircuit) (marks : Finset (Fin K)) (cutoff : ℕ)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (leftFrame rightFrame : ℕ → Bool)
    (η : S → ℂ) (aux : Matrix S S ℂ) (out : OriginalRankedGraphCoins lam C → master.LiteralPhysicalPath → O → ℂ)
    (ideal : O → ℂ) (err : ℝ) (hErr : 0 ≤ err) (weight : ℝ) (hWeight : 0 ≤ weight) :
    let Ω := amplitudeDensity (aux *ᵥ η)
    let high (f : master.LiteralPhysicalPath) := ∃ j, originalRankedGraphMasterHigh master lam C j marks cutoff f = true
    let kg (f : master.LiteralPhysicalPath) := master.onPath f.1 f.2.1 f.2.2
    let ml f := ({kg f with frame := leftFrame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass columns u Ω
    let mr f := ({kg f with frame := rightFrame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass columns v Ω
    let row (f : master.LiteralPhysicalPath) := (Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ •
      ∑ x : OriginalRankedGraphCoins lam C, if high f then 0 else out x f
    (∀ f, acceptedL1 (centerAccepted ideal (row f)) ≤ err * Real.sqrt (ml f*mr f)) →
    acceptedL1 (centerAccepted ideal ((Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ •
      ∑ x : OriginalRankedGraphCoins lam C, ∑ f : master.LiteralPhysicalPath, if high f then 0 else (weight : ℂ) • out x f)) ≤
      err * weight * Real.sqrt
        (refMass (liveReference (Live p) Ω) u.cipher * refMass (liveReference (Live p) Ω) v.cipher) := by
  intro Ω high kg ml mr row hRow
  have hPSD : Ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star (aux *ᵥ η)
  have hPos (r : MBQCOriginalRankedGraphRecord P p S cap start) (z : MBQCOriginalRosterCoherentSide P.n p S 0) :
      0 ≤ r.referenceMass columns z Ω :=
    (RCLike.nonneg_iff.mp (((liveReference_pos (L := Rows p → Bool) Ω hPSD).mul_mul_conjTranspose_same
      (r.matrix columns (r.fixed z))).trace_nonneg)).1
  have hSum (frame : ℕ → Bool) (z : MBQCOriginalRosterCoherentSide P.n p S 0) :
      (∑ f : master.LiteralPhysicalPath,
        ({kg f with frame := frame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass columns z Ω) =
      refMass (liveReference (Live p) Ω) z.cipher := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    exact ({master with frame := frame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass_complete_paths columns z Ω
  have hForm : (∑ f : master.LiteralPhysicalPath, (weight : ℂ) • row f) =
      (Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ • ∑ x : OriginalRankedGraphCoins lam C,
        ∑ f : master.LiteralPhysicalPath, if high f then 0 else (weight : ℂ) • out x f := by
    unfold row
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ => by
      by_cases h : high f
      · simp only [if_pos h,smul_zero]
      · simp only [if_neg h,smul_smul,mul_comm (weight : ℂ)]
  rw [← hForm]
  have h := graphRecordedWeightedCentered_le ideal row (fun _ => weight) ml mr (fun _ => hWeight)
    (fun f => hPos {kg f with frame := leftFrame} u) (fun f => hPos {kg f with frame := rightFrame} v) err hErr hRow
  have hL : (∑ f : master.LiteralPhysicalPath, ml f) = refMass (liveReference (Live p) Ω) u.cipher := hSum leftFrame u
  have hR : (∑ f : master.LiteralPhysicalPath, mr f) = refMass (liveReference (Live p) Ω) v.cipher := hSum rightFrame v
  rw [← Finset.mul_sum,← Finset.mul_sum,hL,hR] at h
  have hScale (a b : ℝ) : (weight*a)*(weight*b) = weight^2*(a*b) := by ring
  rw [hScale,Real.sqrt_mul (sq_nonneg weight),Real.sqrt_sq hWeight] at h
  simpa only [mul_assoc] using h

end

end QSampVerif.HNTest.NativeMeasurement
