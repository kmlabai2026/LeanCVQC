import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPadTape
import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZBasis
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSlotTransport

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12700
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev RootIndex (jobs : List PreparationTreeKind) := Fin (cczRootJobIndices jobs).length
private abbrev Graph (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2
private abbrev Internal (lam : ℕ) (C : TargetCircuit) :=
  TargetOriginalFourInternalPackets (V lam C) (D lam C) lam C → Report (V lam C) × Report (V lam C)

variable {ambient lam : ℕ} {C : TargetCircuit}
    (R T : NativeCCZRun (V lam C) (D lam C) ambient)
    (hR : R.jobs = Jobs lam C) (hT : T.jobs = Jobs lam C)

private def rootIndex (Q : NativeCCZRun (V lam C) (D lam C) ambient) (hQ : Q.jobs = Jobs lam C) :
    RootIndex (Jobs lam C) ≃ RootIndex Q.jobs :=
  finCongr (congrArg (fun jobs => (cczRootJobIndices jobs).length) hQ.symm)

private def ledgerIndex (Q : NativeCCZRun (V lam C) (D lam C) ambient) (hQ : Q.jobs = Jobs lam C) :
    TargetCCZIndex lam C ≃ RootIndex Q.jobs :=
  (targetCCZRootIndexEquiv lam C).trans (rootIndex Q hQ)

private theorem targetOriginalInternalCCZPacketIndex_sameJobs (i : TargetCCZIndex lam C)
    (node : CCZTreeNode (D lam C)) (p : CCZNodeAuxPacket) :
    targetOriginalInternalCCZPacketIndex R hR i node p = targetOriginalInternalCCZPacketIndex T hT i node p := by
  let r := targetOriginalInternalCCZOtherPacket R hR i node p
  let t := targetOriginalInternalCCZOtherPacket T hT i node p
  have hJob : targetOriginalInternalCCZJob R hR i node p = targetOriginalInternalCCZJob T hT i node p :=
    Fin.ext ((targetOriginalInternalCCZJob_val R hR i node p).trans (targetOriginalInternalCCZJob_val T hT i node p).symm)
  have hOrigin : originalRosterJobIndex (Jobs lam C) r.1.val = originalRosterJobIndex (Jobs lam C) t.1.val :=
    (targetOriginalInternalCCZOtherPacket_job R hR i node p).trans
      (hJob.trans (targetOriginalInternalCCZOtherPacket_job T hT i node p).symm)
  have hIndex : r.1 = t.1 :=
    Subtype.ext ((originalRosterJobEquiv (Jobs lam C)).injective (Subtype.ext hOrigin))
  have hRow : r.2.val = t.2.val :=
    (targetOriginalInternalCCZOtherPacket_row R hR i node p).trans (targetOriginalInternalCCZOtherPacket_row T hT i node p).symm
  have hWidth := congrArg (fun a : TargetOriginalFourOtherJob (V lam C) (D lam C) lam C =>
    (Jobs lam C)[originalRosterJobIndex (Jobs lam C) a.val].logicalWires) hIndex
  exact Subtype.ext (Sigma.ext hIndex ((Fin.heq_ext_iff hWidth).mpr hRow))

private theorem ledgerKey_eq_atIndex (Q : NativeCCZRun (V lam C) (D lam C) ambient) (hQ : Q.jobs = Jobs lam C)
    (keys : Internal lam C) (i : TargetCCZIndex lam C) (node : CCZTreeNode (D lam C)) (p : CCZNodeAuxPacket) :
    targetOriginalCCZLedgerPadEquiv Q hQ keys (ledgerIndex Q hQ i) node p =
      targetOriginalInternalCCZPadEquiv Q hQ keys i node p := by
  change targetOriginalInternalCCZPadEquiv Q hQ keys ((ledgerIndex Q hQ).symm (ledgerIndex Q hQ i)) node p = _
  rw [Equiv.symm_apply_apply]

/-- Any two actual original controllers with the same compiled job
list place the same retained graph and Four key words at the same named
physical forest packets. The statement includes all unopened target pads. -/
theorem targetOriginalForestPhysicalPadEquiv_of_jobs
    (graph : Graph lam C) (root : TargetOriginalFourRootPads (V lam C) lam C)
    (slot : R.OriginalCCZForestSlot lam C) :
    let K := targetOriginalForestPhysicalPadEquiv R (targetOriginalForestPadBanks R hR (graph,root))
    let L := targetOriginalForestPhysicalPadEquiv T (targetOriginalForestPadBanks T hT (graph,root))
    L (R.originalCCZForestSlotTransport T (hR.trans hT.symm) slot) = K slot := by
  intro K L
  let j := R.originalCCZRootIndexEquiv T (hR.trans hT.symm)
  let B := targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C root
  rcases slot with ⟨a,l|n⟩|s
  · obtain ⟨i,rfl⟩ := (rootIndex R hR).surjective a
    have ht : j (rootIndex R hR i) = rootIndex T hT i := Fin.ext rfl
    change (T.originalGraphCCZLeafKeyEquiv hT) graph (j (rootIndex R hR i)) l.1 l.2 =
      (R.originalGraphCCZLeafKeyEquiv hR) graph (rootIndex R hR i) l.1 l.2
    rw [ht]
    have hAt (Q : NativeCCZRun (V lam C) (D lam C) ambient) (hQ : Q.jobs = Jobs lam C) :
        (Q.originalGraphCCZLeafKeyEquiv hQ) graph (rootIndex Q hQ i) l.1 l.2 =
          (originalCCZRosterGraphLeafKeys (V lam C) (D lam C) (Jobs lam C)) graph i l.1 l.2 := by
      change (originalCCZRosterGraphLeafKeys (V lam C) (D lam C) (Jobs lam C)) graph
        ((rootIndex Q hQ).symm (rootIndex Q hQ i)) l.1 l.2 = _
      rw [Equiv.symm_apply_apply]
    exact (hAt T hT).trans (hAt R hR).symm
  · obtain ⟨i,rfl⟩ := (ledgerIndex R hR).surjective a
    have ht : j (ledgerIndex R hR i) = ledgerIndex T hT i := Fin.ext rfl
    change targetOriginalCCZLedgerPadEquiv T hT B.2 (j (ledgerIndex R hR i)) n.1 n.2 =
      targetOriginalCCZLedgerPadEquiv R hR B.2 (ledgerIndex R hR i) n.1 n.2
    rw [ht,ledgerKey_eq_atIndex,ledgerKey_eq_atIndex,targetOriginalInternalCCZPadEquiv_apply,targetOriginalInternalCCZPadEquiv_apply,
      targetOriginalInternalCCZPacketIndex_sameJobs R T hR hT]
  · rfl

end

end QSampVerif
