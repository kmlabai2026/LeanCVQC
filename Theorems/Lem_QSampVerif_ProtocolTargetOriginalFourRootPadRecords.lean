import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourRootPadSplit
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadInput

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 11800
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Four (lam : ℕ) (C : TargetCircuit) := Fin (fourPreparationJobIndices (Jobs lam C)).length
private abbrev I (lam : ℕ) (C : TargetCircuit) := Fin (ambientWidth C.n (targetTicketBits lam C))
private abbrev H (lam : ℕ) (C : TargetCircuit) := TargetHadamardIndex lam C
private abbrev PadPair (v : ℕ) := Report v × Report v

private theorem originalFourRootPacketPads_cast_replay {kind other : PreparationTreeKind} (h : kind = other)
    (v depth : ℕ) (bank : List (Str × List Str)) (r : Fin other.logicalWires) :
    let e := Equiv.cast (congrArg (fun k : PreparationTreeKind => Key (k.resourceRows v)) h)
    originalFourRootPacketPads other v (e (distillationReplayKey
      (kind.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth)) r =
      (padComponents (Positions v)).symm
        (distillationReplayPacketKey (other.distillationOrientation v) bank 0 depth r) := by
  cases h
  intro e
  apply (padComponents (Positions v)).injective
  change padComponents _ (originalFourRootPacketPads kind v
    (distillationReplayKey (kind.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth) r) =
      padComponents _ ((padComponents (Positions v)).symm _)
  rw [originalFourRootPacketPads_apply,Equiv.apply_symm_apply]
  exact congrFun (PreparationTreeKind.binaryResourcePads_replayed kind v bank 0 depth) r

namespace TargetAcceptedLayout

variable {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
  (B : TargetAcceptedLayout v depth ambient lam C)
  (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)

/-- A saved root word, read in the original packet coordinates of its
actual preparation record, gives the verifier's literal packet pad. -/
theorem actualFourRootPacketPad_of_recorded
    (i : Four lam C) (k : PreparationTreeKind)
    (hKind : (Jobs lam C)[originalRosterJobIndex (Jobs lam C) i] = k)
    (bank : List (Str × List Str))
    (hBank : B.roster[(originalRosterJobIndex (Jobs lam C) i).val]? = some (distillationKeyRecords bank))
    (r : Fin k.logicalWires) :
    let F := B.fourReplay gates reports hSlots
    let e := Equiv.cast (congrArg (fun a : PreparationTreeKind => Key (a.resourceRows v)) hKind)
    originalFourRootPacketPads k v (e (F.originalRosterKeyTape.1 i)) r =
      (padComponents (Positions v)).symm
        (distillationReplayPacketKey (k.distillationOrientation v) bank 0 depth r) := by
  intro F e
  let jobs := Jobs lam C
  let j := originalRosterJobIndex jobs i
  let kind : PreparationTreeKind := jobs[j]
  let placement := preparationRosterLeafPlacement v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
    B.tapesLength B.dataFits B.keysFit j
  have hPlacement :
      B.roster[j.val]? = some (distillationKeyRecords (placement.distillationBank B.keys)) := by
    have h := preparationRosterLeafPlacement_at v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
      B.tapesLength B.dataFits B.keysFit j
    let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
    change B.roster[j.val]? = some (tup (preparationSelectedRunBank jobs[j] v B.base placement.first
      (mbqcVerifierCopies 0 0 B.sourceRounds plans) B.keys placement.selected)) at h
    exact h.trans (congrArg some (placement.distillationBank_encode B.keys)).symm
  have he : placement.distillationBank B.keys = bank :=
    targetDistillationKeyRecords_injective (Option.some.inj (hPlacement.symm.trans hBank))
  have hReplay : F.originalRosterKeyTape.1 i =
      distillationReplayKey (kind.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth := by
    have h := F.originalRosterKeyTape_kept i
    change F.originalRosterKeyTape.1 i =
      distillationReplayKey (kind.distillationOrientation v) (terminalDistillationLeaves (placement.distillationBank B.keys))
        0 depth at h
    exact h.trans (congrArg (fun T => distillationReplayKey (kind.distillationOrientation v)
      (terminalDistillationLeaves T) 0 depth) he)
  exact (congrArg (fun p => originalFourRootPacketPads k v (e p) r) hReplay).trans
    (originalFourRootPacketPads_cast_replay hKind v depth bank r)

/-- The zero and H parts of the uniform Four root table are exactly
the opening pad words read by the target on the same original roster. -/
theorem actualFourRootPadSplit_selectedInput
    (run : NativeCCZRun v depth ambient) (hJobs : run.jobs = Jobs lam C) (hDepth : 0 < depth)
    (state : NativeCCZKeyState v) (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans v depth B.bits B.perm (Jobs lam C) B.tapes
    let split := targetOriginalFourRootPadSplit v depth lam C F.originalRosterKeyTape.1
    let pad := B.selectedPadInput run hJobs hDepth state initial
    (∀ q : I lam C, ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
    split.1.1 = pad.initial ∧ split.1.2 = pad.hadamard := by
  intro F plans split pad hZero
  refine ⟨?_,?_⟩
  · funext q
    obtain ⟨L,hRecord,hInitial⟩ := hZero q
    let s : I lam C ⊕ H lam C := .inl q
    let i := targetOriginalFourRootJobs v depth lam C s
    have hJob : (originalRosterJobIndex (Jobs lam C) i).val = q.val :=
      congrArg Fin.val (targetOriginalFourRootJobs_job v depth lam C s)
    have hKind : (Jobs lam C)[originalRosterJobIndex (Jobs lam C) i] = .zero :=
      targetOriginalFourRootJobs_kind v depth lam C s
    have hBank : B.roster[(originalRosterJobIndex (Jobs lam C) i).val]? =
        some (distillationKeyRecords (L.distillationBank B.keys)) :=
      (congrArg (fun j => B.roster[j]?) hJob).trans hRecord
    have hp := B.actualFourRootPacketPad_of_recorded hSlots i .zero hKind (L.distillationBank B.keys)
      hBank ⟨0,by decide⟩
    have hProjection := targetOriginalFourRootPadSplit_initial v depth lam C F.originalRosterKeyTape.1 q
    exact hProjection.trans (hp.trans (congrArg (padComponents (Positions v)).symm hInitial.symm))
  · funext q
    let s : I lam C ⊕ H lam C := .inr q
    let i := targetOriginalFourRootJobs v depth lam C s
    let addr := targetInstructionRosterBase lam C q.val.val
    have hJob : (originalRosterJobIndex (Jobs lam C) i).val = addr :=
      congrArg Fin.val (targetOriginalFourRootJobs_job v depth lam C s)
    have hKind : (Jobs lam C)[originalRosterJobIndex (Jobs lam C) i] = .hadamard :=
      targetOriginalFourRootJobs_kind v depth lam C s
    obtain ⟨L,_,_,_,hRecord,_⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds lam C B.perm
      B.tapes B.keys B.tapesLength B.dataFits B.keysFit q.val (targetHadamardOperand q) (targetHadamardOperand_gate q)
    have hBank : B.roster[(originalRosterJobIndex (Jobs lam C) i).val]? =
        some (distillationKeyRecords (L.distillationBank B.keys)) :=
      (congrArg (fun j => B.roster[j]?) hJob).trans hRecord
    have h0 := B.actualFourRootPacketPad_of_recorded hSlots i .hadamard hKind (L.distillationBank B.keys)
      hBank ⟨0,by decide⟩
    have h1 := B.actualFourRootPacketPad_of_recorded hSlots i .hadamard hKind (L.distillationBank B.keys)
      hBank ⟨1,by decide⟩
    obtain ⟨ha,hb⟩ := B.selectedPadInput_hadamard run hJobs hDepth state initial q L hRecord
    have hTarget (p : PadPair v) (k : Pad (Positions v)) (h : padComponents _ p = k) :
        (padComponents (Positions v)).symm k = p :=
      (congrArg (padComponents (Positions v)).symm h.symm).trans ((padComponents (Positions v)).symm_apply_apply p)
    exact (targetOriginalFourRootPadSplit_hadamard v depth lam C F.originalRosterKeyTape.1 q).trans
      (Prod.ext (h0.trans (hTarget _ _ ha)) (h1.trans (hTarget _ _ hb)))

end TargetAcceptedLayout

end
end QSampVerif
