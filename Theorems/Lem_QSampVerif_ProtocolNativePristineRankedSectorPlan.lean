import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedSectors
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedGraphGeometry

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativePristineTailMarkedSector protocolNativePristineMarkedSectorForPlans
  protocolRosterPlansFromTape protocolPreparationFrontSetup protocolPreparationPublicSetup
  protocolPreparationGeometry protocolCoinPrecision protocolScale commonInput TargetCircuit.encode

/-- At a fixed private original roster, the same authenticated plans
are used at every pad and mask in the physical marked sector. -/
theorem protocolNativePristineRankedMarkedSector_commonPlans
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let after := List.ofFn (encodePreparationCoins slots bits roster.1 roster.2)
    let boundary := (offset (commonInput lam C)).length
    let tape := List.replicate boundary false++after
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
    (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
      protocolNativePristineMarkedSectorForPlans S b front prior V suffix family lam C P reference width
        plans hGeo (List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after)
        (fun i => if i = o then 1 else 0) T f (256*(8*protocolScale lam C.encode.length)) majority q word neg := by
  intro m bits slots Pad Mask after boundary tape plans hGeo
  unfold protocolNativePristineRankedMarkedSector
  apply congrArg (((Fintype.card Pad : ℂ)⁻¹) • ·)
  refine Finset.sum_congr rfl fun pad _ => congrArg (((Fintype.card Mask : ℂ)⁻¹) • ·) ?_
  refine Finset.sum_congr rfl fun mask _ => ?_
  let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
  have hPlan := (protocolNativePristineGraphPlans_of_roster hFront lam C after pad mask).2
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  have hBase : base =
      List.replicate (protocolNativeSourceCoinWidth S b lam C) false++
        List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after := by
    simp only [base,later,List.append_assoc]
  have hSame : protocolRosterPlansFromTape lam C boundary base = plans := by
    rw [hBase]
    exact hPlan
  unfold protocolNativePristineTailMarkedSector
  change protocolNativePristineMarkedSectorForPlans S b front prior V suffix family lam C P reference width
    (protocolRosterPlansFromTape lam C boundary base) (protocolRosterPlansFromTape_geometry lam C boundary base)
    later (fun i => if i = o then 1 else 0) T f (256*(8*protocolScale lam C.encode.length)) majority q word neg = _
  let read (ps : List MBQCCopyPlan) (hps : ps.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :=
    protocolNativePristineMarkedSectorForPlans S b front prior V suffix family lam C P reference width
      ps hps later (fun i => if i = o then 1 else 0) T f (256*(8*protocolScale lam C.encode.length)) majority q word neg
  have hRead (ps₁ ps₂ : List MBQCCopyPlan)
      (h₁ : ps₁.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C)
      (h₂ : ps₂.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C)
      (he : ps₁ = ps₂) : read ps₁ h₁ = read ps₂ h₂ := by subst ps₂; rfl
  exact hRead _ _ _ _ hSame

end QSampVerif.HNTest.NativeMeasurement
