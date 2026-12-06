import Theorems.Lem_QSampVerif_ProtocolNativePristineSourceRealization
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphSeedInverse

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativeSourceCoinWidth protocolPreparationGeometry protocolRosterPlansFromTape
  protocolPreparationFrontSetup commonInput

/-- The original setup fields and padded source length are common
across private rosters. Only the active mode word uses the private
copy choices and colors. -/
theorem protocolNativePristineGraphSetup_modes (b lam : ℕ) (C : TargetCircuit)
    (source : PublicSource) (suffixCap boundary : ℕ) (left right : Str) :
    let plans (tape : Str) := protocolRosterPlansFromTape lam C boundary tape
    let p (tape : Str) := protocolPreparationFrontSetup source b lam C suffixCap (plans tape)
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    {p left with modes := (p right).modes} = p right ∧
      (p left).modes.length = (p right).modes.length ∧
      (p left).modes.drop m = (p right).modes.drop m := by
  intro plans p m
  let modes (tape : Str) := rspCopyModes ((plans tape).map MBQCCopyPlan.shape)
  have hWidth (tape : Str) : (modes tape).length = m := by
    unfold modes
    rw [mbqcSourceModes_width]
    simpa only [plans,m,mbqcVertexCount,List.map_map,MBQCCopyPlan.dimensions,Function.comp_def] using
      congrArg mbqcVertexCount (protocolRosterPlansFromTape_geometry lam C boundary tape)
  let d := 8*protocolScale lam C.encode.length
  have hSideRaw : rspGridSide (max d (modes left).length) = rspGridSide (max d (modes right).length) :=
    congrArg (fun N => rspGridSide (max d N)) ((hWidth left).trans (hWidth right).symm)
  have hSide : (p left).side = (p right).side := by
    unfold p protocolPreparationFrontSetup rspSetupFromModes
    exact hSideRaw
  constructor
  · unfold p protocolPreparationFrontSetup rspSetupFromModes
    dsimp only
    rw [show rspGridSide (max d (rspCopyModes ((plans left).map MBQCCopyPlan.shape)).length) =
      rspGridSide (max d (rspCopyModes ((plans right).map MBQCCopyPlan.shape)).length) from hSideRaw]
  · constructor
    · rw [show (p left).modes.length = (p left).side*(p left).side from
        (protocolPreparationFrontSetup_valid source b lam C suffixCap (plans left)).2.2.2.2,
        show (p right).modes.length = (p right).side*(p right).side from
        (protocolPreparationFrontSetup_valid source b lam C suffixCap (plans right)).2.2.2.2]
      exact congrArg (fun j : ℕ => j*j) hSide
    · unfold p protocolPreparationFrontSetup rspSetupFromModes
      change (rspPaddedModes d (modes left)).drop m = (rspPaddedModes d (modes right)).drop m
      unfold rspPaddedModes
      rw [List.drop_left' (hWidth left),List.drop_left' (hWidth right),hWidth left,hWidth right]

/-- On the original compiled verifier, the private roster begins just
after the original source words, initial pad words and sweep-mask words. -/
theorem protocolNativePristineGraphBoundary_eq {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) :
    let x := commonInput lam C
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    (offset x).length = protocolNativeSourceCoinWidth S b lam C+(4*m+m) := by
  intro x m
  let boundary := (offset x).length
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let count := N*rspAttemptCoinWidth S p.security p.depth p.bits
  have hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  have hSizes := protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo
  have hN : N = protocolPreparationPublicAttempts lam C := hSizes.2.symm
  have hCount : count = protocolNativeSourceCoinWidth S b lam C := by
    unfold count
    rw [hN]
    unfold p protocolPreparationFrontSetup protocolNativeSourceCoinWidth
    rfl
  have hM : mbqcPlanVertices plans = m := congrArg mbqcVertexCount hGeo
  have hOffset : offset x = unary (rspFrontPreparationOffset S p plans) := (hFront lam C tape).2.2.2.2.1
  have hLength := (congrArg List.length hOffset).trans List.length_replicate
  change boundary = count+4*mbqcPlanVertices plans+mbqcPlanVertices plans at hLength
  rw [hCount,hM] at hLength
  exact hLength.trans (Nat.add_assoc ..)

/-- For one original private roster, replacing the exact raw graph pad
and sweep-mask words keeps the common public graph plans and compiled
source mode list. The roster parser reads precisely the same suffix. -/
theorem protocolNativePristineGraphPlans_of_roster {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (after : Str) :
    let x := commonInput lam C
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let boundary := (offset x).length
    let referenceTape := List.replicate boundary false++after
    ∀ (pad : Fin m → Qubits 4) (mask : Qubits m),
    let tape := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++
      List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
    tape.drop boundary = after ∧
      protocolRosterPlansFromTape lam C boundary tape = protocolRosterPlansFromTape lam C boundary referenceTape := by
  intro x m boundary referenceTape pad mask tape
  let pre := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++
    List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask
  have hBoundary : boundary = protocolNativeSourceCoinWidth S b lam C+(4*m+m) :=
    protocolNativePristineGraphBoundary_eq hFront lam C referenceTape
  have hPre : pre.length = boundary := by
    simp only [pre,List.length_append,List.length_replicate,List.length_ofFn,hBoundary,Nat.add_assoc]
  have hDrop : tape.drop boundary = after := by
    rw [show tape = pre++after from rfl,← hPre,List.drop_left]
  have hRef : referenceTape.drop boundary = after := by
    change (List.replicate boundary false++after).drop boundary = after
    exact List.drop_left' List.length_replicate
  exact ⟨hDrop,TriorthogonalCCZ.protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape referenceTape le_rfl
    (hDrop.trans hRef.symm)⟩

end QSampVerif.HNTest.NativeMeasurement
