import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourPadReadout
import Theorems.Lem_QSampVerif_CCZNativePreparedAuxRoster

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9400
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

abbrev TargetOriginalCodeLevel (lam : ℕ) (C : TargetCircuit) := Nat.clog 3 ((protocolScale lam C.encode.length)^3)

abbrev TargetOriginalTreeDepth (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Four (lam : ℕ) (C : TargetCircuit) := Fin (fourPreparationJobIndices (Jobs lam C)).length

/-- The actual CCZ forest indices used by the target controller. -/
abbrev TargetOriginalInternalCCZPacket (lam : ℕ) (C : TargetCircuit) :=
  TargetCCZIndex lam C × (CCZTreeNode (D lam C) × CCZNodeAuxPacket)

variable {ambient lam : ℕ} {C : TargetCircuit}
  (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)

/-- Transport the target instruction into the corresponding original Section 10 ledger slot. -/
def targetOriginalCCZLedgerIndex (i : TargetCCZIndex lam C) : Fin (cczRootJobIndices R.jobs).length :=
  Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)

private theorem rosterIndex_transport_kind {L M : List PreparationTreeKind} (h : L = M) (j : Fin L.length) :
    M[Fin.cast (congrArg List.length h) j] = L[j] := by cases h; rfl

/-- The original global preparation job for one unopened CCZ node packet. -/
def targetOriginalInternalCCZJob (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C)) (p : CCZNodeAuxPacket) :
    Fin (Jobs lam C).length :=
  let root := R.rootAt (targetOriginalCCZLedgerIndex R hJobs i)
  Fin.cast (congrArg List.length (root.jobsEq.symm.trans hJobs))
    (cczGlobalAuxJob root.before root.after node (cczPreparedAuxPacketEquiv p))

theorem targetOriginalInternalCCZJob_kind (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C)) (p : CCZNodeAuxPacket) :
    (Jobs lam C)[targetOriginalInternalCCZJob R hJobs i node p] = (cczPreparedAuxPacketEquiv p).kind :=
  let root := R.rootAt (targetOriginalCCZLedgerIndex R hJobs i)
  (rosterIndex_transport_kind (root.jobsEq.symm.trans hJobs) _).trans
    (cczGlobalAuxJob_kind root.before root.after node (cczPreparedAuxPacketEquiv p))

theorem targetOriginalInternalCCZJob_val (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C)) (p : CCZNodeAuxPacket) :
    (targetOriginalInternalCCZJob R hJobs i node p).val =
      cczNodeRosterBase (targetInstructionRosterBase lam C i.val.val+cczEvaluationJobs.length)
        (cczTreeNodeOrdinal node).val+(cczPreparedAuxPacketEquiv p).job.val := by
  let root := R.rootAt (targetOriginalCCZLedgerIndex R hJobs i)
  change (cczGlobalAuxJob root.before root.after node (cczPreparedAuxPacketEquiv p)).val = _
  have hBase : root.before.length = targetInstructionRosterBase lam C i.val.val := targetCCZRootIndex_base i R hJobs
  rw [cczGlobalAuxJob_val,hBase]

private theorem cczPreparationGate_len (depth : ℕ) :
    (gatePreparationJobs (cczDistillationNodes depth) true).length = cczEvaluationJobs.length+271*cczDistillationNodes depth := by
  rw [gatePreparationJobs,List.length_append]
  generalize cczDistillationNodes depth = n
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,CCZPreparedAuxPacket.cczDistillationNodeJobs_length,Nat.mul_succ,Nat.add_comm]

/-- The original node inputs occupy exactly the tail of their instruction's allotted job interval. -/
theorem targetOriginalInternalCCZInterval_end (i : TargetCCZIndex lam C) :
    targetInstructionRosterBase lam C (i.val.val+1) =
      targetInstructionRosterBase lam C i.val.val+cczEvaluationJobs.length+271*cczDistillationNodes (D lam C) := by
  have hTag : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i.val] = true := Bool.eq_true_of_not_eq_false i.property
  rw [targetInstructionRosterBase_succ lam C i.val,hTag,cczPreparationGate_len]
  exact (Nat.add_assoc _ _ _).symm

include R hJobs in
/-- Select the original CCZ evaluation prefix at its absolute roster index. -/
theorem targetOriginalInternalCCZEvaluation_at (i : TargetCCZIndex lam C) (j : Fin cczEvaluationJobs.length) :
    (Jobs lam C)[targetInstructionRosterBase lam C i.val.val+j.val]? = some cczEvaluationJobs[j] := by
  let root := R.rootAt (targetOriginalCCZLedgerIndex R hJobs i)
  have he : Jobs lam C = cczGlobalJobs (D lam C) root.before root.after := hJobs.symm.trans root.jobsEq
  have hBase : root.before.length = targetInstructionRosterBase lam C i.val.val := targetCCZRootIndex_base i R hJobs
  rw [he,← hBase]
  simp only [cczGlobalJobs,gatePreparationJobs,List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_append_left j.isLt,
    List.getElem?_eq_getElem j.isLt]
  rfl

theorem targetOriginalInternalCCZJob_interval (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C)) (p : CCZNodeAuxPacket) :
    targetInstructionRosterBase lam C i.val.val+cczEvaluationJobs.length ≤ (targetOriginalInternalCCZJob R hJobs i node p).val ∧
      targetCCZRosterInterval i (targetOriginalInternalCCZJob R hJobs i node p).val := by
  have hEnd := targetOriginalInternalCCZInterval_end i
  have hPacket := (cczPreparedAuxPacketEquiv p).job.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
  have hNode := (cczTreeNodeOrdinal node).isLt
  unfold targetCCZRosterInterval
  rw [targetOriginalInternalCCZJob_val,hEnd,cczNodeRosterBase]
  simp only [CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
  omega

private theorem targetOriginalInternalCCZJob_nonCCZ (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C))
    (p : CCZNodeAuxPacket) : (Jobs lam C)[targetOriginalInternalCCZJob R hJobs i node p] ≠ .ccz := by
  rw [targetOriginalInternalCCZJob_kind]
  rcases cczPreparedAuxPacketEquiv p with a | (a | (a | a)) <;> intro h <;> cases h

private def targetOriginalInternalCCZFourJob (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C))
    (p : CCZNodeAuxPacket) : Four lam C :=
  (originalRosterJobEquiv (Jobs lam C)).symm
    ⟨targetOriginalInternalCCZJob R hJobs i node p,targetOriginalInternalCCZJob_nonCCZ R hJobs i node p⟩

private theorem targetOriginalInternalCCZFourJob_index (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C))
    (p : CCZNodeAuxPacket) : originalRosterJobIndex (Jobs lam C) (targetOriginalInternalCCZFourJob R hJobs i node p) =
      targetOriginalInternalCCZJob R hJobs i node p :=
  congrArg Subtype.val ((originalRosterJobEquiv (Jobs lam C)).apply_symm_apply _)

private theorem targetOriginalInternalCCZFourJob_unselected (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C))
    (p : CCZNodeAuxPacket) :
    targetOriginalInternalCCZFourJob R hJobs i node p ∉ Set.range (targetOriginalFourRootJobs (V lam C) (D lam C) lam C) := by
  rintro ⟨s,hs⟩
  let root := targetOriginalFourRoots (V lam C) (D lam C) lam C s
  have hj : root.1 = targetOriginalInternalCCZJob R hJobs i node p :=
    (targetOriginalFourRootJobs_job (V lam C) (D lam C) lam C s).symm.trans
      ((congrArg (originalRosterJobIndex (Jobs lam C)) hs).trans (targetOriginalInternalCCZFourJob_index R hJobs i node p))
  have hi := (targetOriginalInternalCCZJob_interval R hJobs i node p).2
  exact targetOriginalFourRoot_not_inCCZ (a := root) ⟨s,rfl⟩ i (hj ▸ hi)

/-- A Section 10 node packet is a decorated packet of the corresponding original retained Four root. -/
def targetOriginalInternalCCZOtherPacket (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C))
    (p : CCZNodeAuxPacket) : TargetOriginalFourOtherPacket (V lam C) (D lam C) lam C :=
  let j := targetOriginalInternalCCZFourJob R hJobs i node p
  let hk := (congrArg (fun j : Fin (Jobs lam C).length => (Jobs lam C)[j])
    (targetOriginalInternalCCZFourJob_index R hJobs i node p)).trans (targetOriginalInternalCCZJob_kind R hJobs i node p)
  ⟨⟨j,targetOriginalInternalCCZFourJob_unselected R hJobs i node p⟩,
    Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) (cczPreparedAuxPacketEquiv p).packet⟩

theorem targetOriginalInternalCCZOtherPacket_job (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C))
    (p : CCZNodeAuxPacket) :
    originalRosterJobIndex (Jobs lam C) (targetOriginalInternalCCZOtherPacket R hJobs i node p).1.val =
      targetOriginalInternalCCZJob R hJobs i node p :=
  targetOriginalInternalCCZFourJob_index R hJobs i node p

theorem targetOriginalInternalCCZOtherPacket_row (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C))
    (p : CCZNodeAuxPacket) :
    (targetOriginalInternalCCZOtherPacket R hJobs i node p).2.val = (cczPreparedAuxPacketEquiv p).packet.val := rfl

/-- Internal Section 10 node inputs use the part of the Four pad table left after releasing the fresh target pads. -/
def targetOriginalInternalCCZPacketIndex (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C))
    (p : CCZNodeAuxPacket) : TargetOriginalFourInternalPackets (V lam C) (D lam C) lam C := by
  let a := targetOriginalInternalCCZOtherPacket R hJobs i node p
  refine ⟨a,?_⟩
  rintro ⟨⟨j,q⟩,he⟩
  have ha := congrArg (fun r : TargetOriginalFourOtherPacket (V lam C) (D lam C) lam C =>
    (originalRosterJobIndex (Jobs lam C) r.1.val).val) he
  rw [targetOriginalCCZAuxFourPackets_job,targetOriginalInternalCCZOtherPacket_job] at ha
  obtain ⟨hStart,hHere⟩ := targetOriginalInternalCCZJob_interval R hJobs i node p
  have hSame := targetCCZRosterInterval_unique j i _ (targetOriginalCCZAux_inInterval j q) (ha.symm ▸ hHere)
  subst j
  have hOff := (List.getElem?_eq_some_iff.mp q.rosterKind).choose
  omega

end
end QSampVerif
