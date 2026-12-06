import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZAuxPadSplit
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourRootPadRecords

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 11800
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
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev I (lam : ℕ) (C : TargetCircuit) := Fin (ambientWidth C.n (targetTicketBits lam C))
private abbrev PadPair (v : ℕ) := Report v × Report v

private theorem originalFourRootDecoratedPacketPads_cast (v : ℕ) {kind k : PreparationTreeKind}
    (hk : kind = k) (p : Key (kind.resourceRows v)) (r : Fin k.logicalWires) :
    originalFourRootDecoratedPacketPads kind v p (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) =
      originalFourRootDecoratedPacketPads k v (Equiv.cast (congrArg (fun k : PreparationTreeKind => Key (k.resourceRows v)) hk) p) r := by
  cases hk
  rfl

private theorem targetCCZRootIndex_base {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = Jobs lam C) :
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    (R.rootAt k).before.length = targetInstructionRosterBase lam C i.val.val := by
  intro k
  have hi : (cczRootJobIndices R.jobs)[k.val]? = some (targetInstructionRosterBase lam C i.val.val) := by
    change (cczRootJobIndices R.jobs)[(targetCCZRootIndexEquiv lam C i).val]? = _
    rw [hJobs,targetCCZRootIndexEquiv_val]
    exact targetCCZRootIndex_at i
  rw [List.getElem?_eq_getElem k.isLt,Option.some.injEq] at hi
  exact (R.rootAt k).prefixLength.trans hi

namespace TargetAcceptedLayout

variable {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
  (B : TargetAcceptedLayout v depth ambient lam C)
  (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)

/-- The independently opened auxiliary field of the retained Four table supplies the actual original
CCZ target pads, with the two original gadget decorations already applied. -/
theorem actualFourCompletePadSplit_cczAux (run : NativeCCZRun v depth ambient) (hJobs : run.jobs = Jobs lam C)
    (hRoster : run.roster = B.roster) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
    (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (i : TargetCCZIndex lam C) (packet : TargetCCZAuxPacket) :
    let F := B.fourReplay gates reports hSlots
    (targetOriginalFourCompletePadSplit v depth lam C F.originalRosterKeyTape.1).2.1 (i,packet) =
      ((B.selectedPadInput run hJobs hDepth state initial).ccz i).2 packet := by
  intro F
  let j := targetOriginalCCZAuxFourJob i packet
  let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
  let root := run.rootAt k
  let A := (root.layout.targetAuxiliaryBank_exists root.keyDigits).choose
  let bank := (tup (A.wires packet),A.rootDigits packet) :: A.tail packet
  let kind := (Jobs lam C)[originalRosterJobIndex (Jobs lam C) j]
  let hk : kind = packet.kind := targetOriginalCCZAuxFourJob_kind i packet
  let e := Equiv.cast (congrArg (fun k : PreparationTreeKind => Key (k.resourceRows v)) hk)
  have hJob : (originalRosterJobIndex (Jobs lam C) j).val = root.before.length+packet.jobOffset :=
    (congrArg Fin.val (targetOriginalCCZAuxFourJob_index i packet)).trans
      (congrArg (·+packet.jobOffset) (targetCCZRootIndex_base i run hJobs).symm)
  have hBank : B.roster[(originalRosterJobIndex (Jobs lam C) j).val]? = some (distillationKeyRecords bank) := by
    have h := congrArg some (A.original packet)
    rw [← List.getElem?_eq_getElem (A.jobFits packet)] at h
    exact (congrArg₂ (fun (l : List Str) (n : ℕ) => l[n]?)
      (root.rosterEq.trans hRoster).symm hJob).trans h
  let original := distillationReplayPacketKey (packet.kind.distillationOrientation v) bank 0 depth
  let read := originalFourRootPacketPads packet.kind v (e (F.originalRosterKeyTape.1 j))
  have hRead : read = (padComponents (Positions v)).symm ∘ original :=
    funext fun r => B.actualFourRootPacketPad_of_recorded hSlots j packet.kind hk bank hBank r
  let p := distillationReplayKey (packet.kind.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth
  let raw := originalFourRootPacketPads packet.kind v p
  have hRaw : raw = (padComponents (Positions v)).symm ∘ original := by
    funext r
    apply (padComponents (Positions v)).injective
    rw [originalFourRootPacketPads_apply,Function.comp_apply,Equiv.apply_symm_apply]
    exact congrFun (PreparationTreeKind.binaryResourcePads_replayed packet.kind v bank 0 depth) r
  have hEq := congrArg (fun keys => originalFourRootPacketDecoration v packet.kind keys packet.row) (hRead.trans hRaw.symm)
  let pad := ((B.selectedPadInput run hJobs hDepth state initial).ccz i).2 packet
  have hPad := (B.selectedPadInput_ccz run hJobs hDepth state initial i).2 A packet
  have hPhysical : originalFourRootDecoratedPacketPads packet.kind v p packet.row = pad := by
    apply (padComponents (Positions v)).injective
    exact (originalFourRootDecoratedPacketPads_replayed packet.kind v depth bank packet.row).trans hPad
  have hCast := originalFourRootDecoratedPacketPads_cast v hk (F.originalRosterKeyTape.1 j) packet.row
  exact (targetOriginalFourCompletePadSplit_auxiliary v depth lam C F.originalRosterKeyTape.1 i packet).trans
    (hCast.trans (hEq.trans hPhysical))

end TargetAcceptedLayout
end
end QSampVerif
