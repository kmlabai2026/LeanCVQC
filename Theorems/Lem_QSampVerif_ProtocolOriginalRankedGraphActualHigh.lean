import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphActualFiber
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPairCell
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPairedHigh

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolPreparationJobs protocolPreparationCoinSlots protocolScale
  protocolRosterPlansFromTape originalRankedGraphPlansFromExactCoins

private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i

/-- The signed high graph contribution uses the two original positive
references at their respective physical Fourier frames. The rank
mean includes the exact colors and selected subset of every job. -/
theorem originalRankedGraphActualHigh_centered {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {K : ℕ}
    (front prior Vfy : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (earlier : Str) (cap start : ℕ)
    {p : List MBQCCopyPlan} (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (leftFrame rightFrame : ℕ → Bool)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ)
    (cutoff : ℕ) (weight : ℝ) (hWeight : 0 ≤ weight)
    (cell : ∀ x : OriginalRankedGraphCoins lam C,
      OriginalRankedGraphPairCell master A O (originalRankedGraphPlansFromExactCoins lam C earlier x))
    (hLeft : ∀ x, ((cell x).arm false leftFrame).Valid front prior Vfy lam C decode marks η u)
    (hRight : ∀ x, ((cell x).arm true rightFrame).Valid front prior Vfy lam C decode marks η v)
    (ideal : O → ℝ) (hIdeal : ∀ o, 0 ≤ ideal o) (hIdealSum : ∑ o, ideal o = 1) :
    let Ω := amplitudeDensity (aux *ᵥ η)
    let ml := refMass (liveReference (Live p) Ω) u.cipher
    let mr := refMass (liveReference (Live p) Ω) v.cipher
    let high := fun j (_ : OriginalRankedGraphCoins lam C) f => originalRankedGraphMasterHigh master lam C j marks cutoff f
    let out (x : OriginalRankedGraphCoins lam C) (f : master.LiteralPhysicalPath) := (cell x).output leftFrame rightFrame aux f
    acceptedL1 (centerAccepted (fun o => (ideal o : ℂ)) ((Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ •
      ∑ x : OriginalRankedGraphCoins lam C, ∑ f : master.LiteralPhysicalPath,
        if ∃ j, high j x f = true then (weight : ℂ) • out x f else 0)) ≤
      2*(((protocolPreparationJobs lam C).length : ℝ)*Real.exp (-(cutoff : ℝ)/16)*weight)*Real.sqrt (ml*mr) := by
  intro Ω ml mr high out
  let plans (i : OriginalRankedGraphCoins lam C × master.LiteralPhysicalPath) := originalRankedGraphPlansFromExactCoins lam C earlier i.1
  let r (i : OriginalRankedGraphCoins lam C × master.LiteralPhysicalPath) : MBQCOriginalRankedGraphRecord P (plans i) S cap start :=
    (master.onPath i.2.1 i.2.2.1 i.2.2.2).transport (cell i.1).geometry
  let obs (i : OriginalRankedGraphCoins lam C × master.LiteralPhysicalPath) := (cell i.1).guardedObserver i.2
  have hObs (i : OriginalRankedGraphCoins lam C × master.LiteralPhysicalPath) :
      ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (obs i) := by
    by_cases h : (cell i.1).active = true
    · exact (by simpa only [obs,OriginalRankedGraphPairCell.guardedObserver,OriginalRankedGraphPairCell.arm,if_pos h]
        using (hLeft i.1).observer i.2 h)
    · intro a
      exact Or.inl (by simp only [obs,OriginalRankedGraphPairCell.guardedObserver,if_neg h,Pi.zero_apply])
  have hΩ : Ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star (aux *ᵥ η)
  have hRef := liveReference_pos (L := Live p) Ω hΩ
  have hL : 0 ≤ ml := (RCLike.nonneg_iff.mp (hRef.mul_mul_conjTranspose_same u.cipher).trace_nonneg).1
  have hR : 0 ≤ mr := (RCLike.nonneg_iff.mp (hRef.mul_mul_conjTranspose_same v.cipher).trace_nonneg).1
  have hFlag (table : ℕ → Bool) (j : Fin (protocolPreparationJobs lam C).length) (f : master.LiteralPhysicalPath) :
      originalRankedGraphMasterHigh {master with frame := table} lam C j marks cutoff f =
        originalRankedGraphMasterHigh master lam C j marks cutoff f := rfl
  have hBound := originalRankedGraphPairedHigh_centered (A := A) (O := O) (Ref := S) (Raw := master.LiteralPhysicalPath)
    (front := front) (prior := prior) (V := Vfy) (P := P) (lam := lam) (C := C) (decode := decode) plans cap start r
    (fun i => (cell i.1).columns) (fun i => (cell i.1).left) (fun i => (cell i.1).right)
    (fun i => MBQCOriginalCopyChoices.ofFunction leftFrame 0 (r i).count)
    (fun i => MBQCOriginalCopyChoices.ofFunction rightFrame 0 (r i).count)
    (fun i => (cell i.1).selected) (fun _ => aux) obs hObs high weight ml mr hWeight hL hR cutoff ideal hIdeal hIdealSum
  unfold out OriginalRankedGraphPairCell.output
  refine hBound ?_ ?_
  · intro j bg
    have h := originalRankedGraphActualHigh_fiber front prior Vfy P lam C decode earlier cap start
      {master with frame := leftFrame} u marks η hη aux cutoff weight hWeight (fun x => (cell x).arm false leftFrame) hLeft j bg
    simpa only [OriginalRankedGraphPairCell.arm_output,Bool.false_eq_true,if_false,hFlag,high,r,obs,ml,Ω] using h
  · intro j bg
    have h := originalRankedGraphActualHigh_fiber front prior Vfy P lam C decode earlier cap start
      {master with frame := rightFrame} v marks η hη aux cutoff weight hWeight (fun x => (cell x).arm true rightFrame) hRight j bg
    simpa only [OriginalRankedGraphPairCell.arm_output,if_true,hFlag,high,r,obs,mr,Ω] using h

end

end QSampVerif.HNTest.NativeMeasurement
