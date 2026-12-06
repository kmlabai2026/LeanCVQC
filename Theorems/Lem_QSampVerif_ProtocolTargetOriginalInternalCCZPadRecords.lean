import Theorems.Lem_QSampVerif_ProtocolTargetOriginalInternalCCZPads
import Theorems.Lem_QSampVerif_ProtocolCCZForestInputPads

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Four (lam : ℕ) (C : TargetCircuit) := Fin (fourPreparationJobIndices (Jobs lam C)).length

private theorem originalFourDecorated_recorded {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (i : Four lam C) (k : PreparationTreeKind) (hKind : (Jobs lam C)[originalRosterJobIndex (Jobs lam C) i] = k)
    (bank : List (Str × List Str))
    (hBank : B.roster[(originalRosterJobIndex (Jobs lam C) i).val]? = some (distillationKeyRecords bank))
    (r : Fin ((Jobs lam C)[originalRosterJobIndex (Jobs lam C) i]).logicalWires) :
    let p := (B.fourReplay gates reports hSlots).originalRosterKeyTape.1 i
    let kind := (Jobs lam C)[originalRosterJobIndex (Jobs lam C) i]
    padComponents (Positions v) (originalFourRootDecoratedPacketPads kind v p r) =
      nativePreparedPacketKeys k v bank 0 depth (Fin.cast (congrArg PreparationTreeKind.logicalWires hKind) r) := by
  intro p kind
  cases hKind
  let raw := originalFourRootPacketPads kind v p
  let key := distillationReplayKey (kind.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth
  let ideal := originalFourRootPacketPads kind v key
  let physical := (padComponents (Positions v)).symm ∘ distillationReplayPacketKey (kind.distillationOrientation v) bank 0 depth
  have hRaw : raw = physical := funext fun r => B.actualFourRootPacketPad_of_recorded hSlots i kind rfl bank hBank r
  have hIdeal : ideal = physical := by
    funext r
    apply (padComponents (Positions v)).injective
    change padComponents (Positions v) (originalFourRootPacketPads kind v key r) =
      padComponents (Positions v) ((padComponents (Positions v)).symm (distillationReplayPacketKey (kind.distillationOrientation v) bank 0 depth r))
    rw [originalFourRootPacketPads_apply,Equiv.apply_symm_apply]
    exact congrFun (PreparationTreeKind.binaryResourcePads_replayed kind v bank 0 depth) r
  have he := congrArg (fun ψ => padComponents (Positions v) (originalFourRootPacketDecoration v kind ψ r)) (hRaw.trans hIdeal.symm)
  exact he.trans (originalFourRootDecoratedPacketPads_replayed kind v depth bank r)

private theorem nativePreparedPacketKeys_transport {v : ℕ} {kind k : PreparationTreeKind}
    (h : kind = k) (bank : List (Str × List Str)) (first depth : ℕ) (r : Fin kind.logicalWires) :
    nativePreparedPacketKeys kind v bank first depth r =
      nativePreparedPacketKeys k v bank first depth (Fin.cast (congrArg PreparationTreeKind.logicalWires h) r) := by
  cases h
  rfl

/-- The independent Section 10 table decoded from the original retained Four roots
is exactly the fresh actual pad table read at every node in the original CCZ forest. -/
theorem TargetAcceptedLayout.actualFourPadBanks_internalCCZ
    {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C)) (packet : CCZNodeAuxPacket) :
    let raw := (B.fourReplay gates reports hSlots).originalRosterKeyTape.1
    let retained := (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C raw).2
    let P := R.originalCCZReplayBlock B hJobs (targetOriginalCCZLedgerIndex R hJobs i)
    targetOriginalInternalCCZPadEquiv R hJobs retained i node packet = P.originalPacketPad (.inr (node,packet)) B.keyDigits := by
  intro raw retained P
  let a := targetOriginalInternalCCZPacketIndex R hJobs i node packet
  let j := a.val.1.val
  let global := originalRosterJobIndex (Jobs lam C) j
  let s := cczPreparedAuxPacketEquiv packet
  let source := P.originalPacketKey (.inr (node,packet)) B.keyDigits
  have hOrigin : source.job.val = (targetOriginalInternalCCZJob R hJobs i node packet).val := rfl
  have hJob : global = targetOriginalInternalCCZJob R hJobs i node packet := targetOriginalInternalCCZOtherPacket_job R hJobs i node packet
  have he : P.roster = B.roster := B.originalCCZBlock_roster _
  have hRecord : B.roster[global.val]? = some (distillationKeyRecords source.bank) := by
    rw [← he,hJob,← hOrigin,List.getElem?_eq_getElem source.job.isLt]
    exact congrArg some source.jobRecord
  have hk : (Jobs lam C)[global] = s.kind :=
    (congrArg (fun r : Fin (Jobs lam C).length => (Jobs lam C)[r]) hJob).trans (targetOriginalInternalCCZJob_kind R hJobs i node packet)
  have hSource : source.kind = s.kind := cczGlobalAuxJob_kind _ _ node s
  have hProjected := targetOriginalFourCompletePadSplit_internal (V lam C) (D lam C) lam C raw a
  have hRead := originalFourDecorated_recorded B hSlots j s.kind hk source.bank hRecord a.val.2
  have hRow : Fin.cast (congrArg PreparationTreeKind.logicalWires hk) a.val.2 = s.packet :=
    Fin.ext (targetOriginalInternalCCZOtherPacket_row R hJobs i node packet)
  have hSourceRow : Fin.cast (congrArg PreparationTreeKind.logicalWires hSource) source.row = s.packet := Fin.ext rfl
  rw [hRow] at hRead
  have hNative := nativePreparedPacketKeys_transport (v := V lam C) hSource source.bank source.first source.height source.row
  rw [hSourceRow] at hNative
  change P.originalPacketPad (.inr (node,packet)) B.keyDigits = nativePreparedPacketKeys s.kind (V lam C) source.bank 0 (D lam C) s.packet at hNative
  exact (targetOriginalInternalCCZPadEquiv_apply R hJobs retained i node packet).trans
    ((congrArg (padComponents (Positions (V lam C))) hProjected).trans (hRead.trans hNative.symm))

end
end QSampVerif
