import Theorems.Lem_QSampVerif_ProtocolTargetOriginalInternalCCZGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAuxPadCoverage
import Theorems.Lem_QSampVerif_CCZNativeNodePreparedBasis

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev PadPair (v : ℕ) := Report v × Report v
private abbrev Other (lam : ℕ) (C : TargetCircuit) := TargetOriginalFourOtherPacket (V lam C) (D lam C) lam C
private abbrev Internal (lam : ℕ) (C : TargetCircuit) := TargetOriginalFourInternalPackets (V lam C) (D lam C) lam C

variable {ambient lam : ℕ} {C : TargetCircuit}
  (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)

private def otherJob (q : Other lam C) : Fin (Jobs lam C).length := originalRosterJobIndex (Jobs lam C) q.1.val

private theorem otherPacket_eq {a b : Other lam C} (hJob : (otherJob a).val = (otherJob b).val) (hRow : a.2.val = b.2.val) : a = b := by
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := b
  have he : i = j := Subtype.ext ((originalRosterJobEquiv (Jobs lam C)).injective (Subtype.ext (Fin.ext hJob)))
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hRow)

private theorem otherJob_nonCCZ (q : Other lam C) : (Jobs lam C)[otherJob q] ≠ .ccz :=
  ((originalRosterJobEquiv (Jobs lam C)) q.1.val).property

private theorem targetOriginalInternalCCZPacketIndex_injective :
    Function.Injective (fun p : TargetOriginalInternalCCZPacket lam C => targetOriginalInternalCCZPacketIndex R hJobs p.1 p.2.1 p.2.2) := by
  rintro ⟨i,node,p⟩ ⟨j,next,q⟩ h
  have he := congrArg Subtype.val h
  change targetOriginalInternalCCZOtherPacket R hJobs i node p = targetOriginalInternalCCZOtherPacket R hJobs j next q at he
  have hAt := congrArg otherJob he
  change originalRosterJobIndex (Jobs lam C) (targetOriginalInternalCCZOtherPacket R hJobs i node p).1.val =
    originalRosterJobIndex (Jobs lam C) (targetOriginalInternalCCZOtherPacket R hJobs j next q).1.val at hAt
  rw [targetOriginalInternalCCZOtherPacket_job,targetOriginalInternalCCZOtherPacket_job] at hAt
  have hi := (targetOriginalInternalCCZJob_interval R hJobs i node p).2
  have hj := (targetOriginalInternalCCZJob_interval R hJobs j next q).2
  have hGate : i = j := targetCCZRosterInterval_unique i j _ hi (hAt.symm ▸ hj)
  subst j
  let root := R.rootAt (targetOriginalCCZLedgerIndex R hJobs i)
  have hv := congrArg (fun j : Fin (Jobs lam C).length => j.val) hAt
  have hGlobal : (cczGlobalAuxJob root.before root.after node (cczPreparedAuxPacketEquiv p)).val =
      (cczGlobalAuxJob root.before root.after next (cczPreparedAuxPacketEquiv q)).val := hv
  obtain ⟨hn,hLocal⟩ := cczGlobalAuxJob_same root.before root.after node next _ _ hGlobal
  have hRow : (cczPreparedAuxPacketEquiv p).packet.val = (cczPreparedAuxPacketEquiv q).packet.val :=
    (targetOriginalInternalCCZOtherPacket_row R hJobs i node p).symm.trans
      ((congrArg (fun a : Other lam C => a.2.val) he).trans (targetOriginalInternalCCZOtherPacket_row R hJobs i next q))
  exact Prod.ext rfl (Prod.ext hn (cczPreparedAuxPacketEquiv.injective (preparedAuxPacket_injective (Prod.ext hLocal hRow))))

private theorem otherPacket_inCCZ (q : Other lam C) : ∃ i : TargetCCZIndex lam C, targetCCZRosterInterval i (otherJob q).val := by
  let a := (⟨otherJob q,originalRosterRootLeaf (D lam C) q.1.val⟩ : Σ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)))
  rcases targetOriginalFourRoot_or_ccz (v := V lam C) (a := a) (Or.inr rfl) with hFirst | hCCZ
  · obtain ⟨s,hs⟩ := hFirst
    have hJob := (targetOriginalFourRootJobs_job (V lam C) (D lam C) lam C s).trans (congrArg Sigma.fst hs)
    have hFour : targetOriginalFourRootJobs (V lam C) (D lam C) lam C s = q.1.val :=
      (originalRosterJobEquiv (Jobs lam C)).injective (Subtype.ext hJob)
    exact (q.1.property ⟨s,hFour⟩).elim
  · exact hCCZ

include R hJobs in
private theorem originalInternalPacket_outsideEvaluation (q : Internal lam C) (i : TargetCCZIndex lam C)
    (hi : targetCCZRosterInterval i (otherJob q.val).val) :
    targetInstructionRosterBase lam C i.val.val+cczEvaluationJobs.length ≤ (otherJob q.val).val := by
  let job := otherJob q.val
  let base := targetInstructionRosterBase lam C i.val.val
  by_contra h
  have hBefore : base ≤ job.val := hi.1
  have hWithin : job.val-base < cczEvaluationJobs.length := by
    change ¬base+cczEvaluationJobs.length ≤ job.val at h
    omega
  let j : Fin cczEvaluationJobs.length := ⟨job.val-base,hWithin⟩
  have hIndex : base+j.val = job.val := Nat.add_sub_of_le hBefore
  have hk : (Jobs lam C)[job] = cczEvaluationJobs[j] := by
    have hJob := targetOriginalInternalCCZEvaluation_at R hJobs i j
    rw [show targetInstructionRosterBase lam C i.val.val+j.val = job.val from hIndex,
      List.getElem?_eq_getElem job.isLt] at hJob
    exact Option.some.inj hJob
  have hPos : 0 < j.val := by
    by_contra hn
    have hv : j.val = 0 := Nat.eq_zero_of_not_pos hn
    have hj : j = ⟨0,by decide⟩ := Fin.ext hv
    have hz := congrArg (fun r : Fin cczEvaluationJobs.length => cczEvaluationJobs[r]) hj
    exact otherJob_nonCCZ q.val (hk.trans (hz.trans rfl))
  let r : Fin cczEvaluationJobs[j].logicalWires := Fin.cast (congrArg PreparationTreeKind.logicalWires hk) q.val.2
  obtain ⟨p,hOffset,hRow⟩ := targetCCZAuxPacket_coversEvaluation j hPos r
  apply q.property
  refine ⟨(i,p),otherPacket_eq ?_ hRow⟩
  change (originalRosterJobIndex (Jobs lam C) (targetOriginalCCZAuxFourPackets (V lam C) (D lam C) lam C (i,p)).1.val).val = job.val
  rw [targetOriginalCCZAuxFourPackets_job,hOffset,hIndex]

private theorem targetOriginalInternalCCZPacketIndex_surjective :
    Function.Surjective (fun p : TargetOriginalInternalCCZPacket lam C => targetOriginalInternalCCZPacketIndex R hJobs p.1 p.2.1 p.2.2) := by
  intro q
  obtain ⟨i,hi⟩ := otherPacket_inCCZ q.val
  let job := otherJob q.val
  let base := targetInstructionRosterBase lam C i.val.val+cczEvaluationJobs.length
  have hLower : base ≤ job.val := originalInternalPacket_outsideEvaluation R hJobs q i hi
  have hUpper : job.val < base+271*cczDistillationNodes (D lam C) := by
    have h := hi.2
    rw [targetOriginalInternalCCZInterval_end] at h
    exact h
  let t := job.val-base
  have ht : t < 271*cczDistillationNodes (D lam C) := by unfold t; omega
  have hn : t/271 < cczDistillationNodes (D lam C) := (Nat.div_lt_iff_lt_mul (by decide : 0 < 271)).2 (by omega)
  have hj : t%271 < cczDistillationNodeJobs.length := by
    rw [CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨node,hNode⟩ := cczTreeNodeOrdinal_surjective (D lam C) ⟨t/271,hn⟩
  obtain ⟨a,hAux⟩ := CCZPreparedAuxJob.index_surjective ⟨t%271,hj⟩
  have hPhysical (r : Fin a.kind.logicalWires) : targetOriginalInternalCCZJob R hJobs i node (a.nodePacket r) = job := by
    apply Fin.ext
    rw [targetOriginalInternalCCZJob_val,a.nodePacket_chart,a.packet_sameJob r,
      ← CCZPreparedAuxJob.index,hNode,hAux,cczNodeRosterBase]
    simp only [CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
    change base+271*(t/271)+t%271 = job.val
    have hMod := Nat.mod_add_div t 271
    unfold t at hMod ⊢
    omega
  have hKind : (Jobs lam C)[job] = a.kind := by
    have h := targetOriginalInternalCCZJob_kind R hJobs i node (a.nodePacket a.first)
    rw [a.nodePacket_chart,a.packet_kind] at h
    exact (congrArg (fun r : Fin (Jobs lam C).length => (Jobs lam C)[r]) (hPhysical a.first).symm).trans h
  let r : Fin a.kind.logicalWires := Fin.cast (congrArg PreparationTreeKind.logicalWires hKind) q.val.2
  refine ⟨(i,node,a.nodePacket r),Subtype.ext (otherPacket_eq ?_ ?_)⟩
  · change (originalRosterJobIndex (Jobs lam C) (targetOriginalInternalCCZOtherPacket R hJobs i node (a.nodePacket r)).1.val).val = job.val
    rw [targetOriginalInternalCCZOtherPacket_job,hPhysical]
  · change (targetOriginalInternalCCZOtherPacket R hJobs i node (a.nodePacket r)).2.val = _
    rw [targetOriginalInternalCCZOtherPacket_row,a.nodePacket_chart,a.packet_row]
    rfl

/-- Reindex all original internal retained Four packet pads by the actual Section 10 root and node ledger. -/
def targetOriginalInternalCCZPacketEquiv : TargetOriginalInternalCCZPacket lam C ≃ Internal lam C :=
  Equiv.ofBijective (fun p => targetOriginalInternalCCZPacketIndex R hJobs p.1 p.2.1 p.2.2)
    ⟨targetOriginalInternalCCZPacketIndex_injective R hJobs,targetOriginalInternalCCZPacketIndex_surjective R hJobs⟩

/-- The remaining Four pad table is exactly one unrestricted independent node auxiliary key table. -/
def targetOriginalInternalCCZPadEquiv : (Internal lam C → PadPair (V lam C)) ≃
    (TargetCCZIndex lam C → CCZTreeNode (D lam C) → CCZNodeAuxPacket → Pad (Positions (V lam C))) :=
  let e := targetOriginalInternalCCZPacketEquiv R hJobs
  let curved := (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)
  (Equiv.arrowCongr e.symm (padComponents (Positions (V lam C)))).trans curved

theorem targetOriginalInternalCCZPadEquiv_apply (keys : Internal lam C → PadPair (V lam C))
    (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C)) (p : CCZNodeAuxPacket) :
    targetOriginalInternalCCZPadEquiv R hJobs keys i node p =
      padComponents (Positions (V lam C)) (keys (targetOriginalInternalCCZPacketIndex R hJobs i node p)) := rfl

end
end QSampVerif
