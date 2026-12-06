import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlSuffix
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZFreeze

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9900

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

variable {v depth ambient lam : ℕ} {C : TargetCircuit}

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

theorem originalCCZReplayBlock_ledgerLivePad (R : NativeCCZRun v depth ambient)
    (B : TargetAcceptedLayout v depth ambient lam C) (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (s : NativeCCZKeyState v) (j : Roots R) (p : CCZTreePacket depth) :
    (R.originalCCZReplayBlock B hJobs j).liveTreePad B.keyDigits s p = R.ledgerLivePad s j p :=
  (R.originalCCZReplayBlock B hJobs j).liveTreePad_eq_of_roster (R.rootAt j).layout
    ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt j).jobsEq)).trans (hRoster.trans (R.rootAt j).rosterEq.symm))
    B.keyDigits (R.rootAt j).keyDigits s p

namespace SuffixGeometryOn

variable {R T : NativeCCZRun v depth ambient} {past : ℕ} (h : R.SuffixGeometryOn T (past*Rounds))

include h in
theorem nodes : R.nodes = T.nodes := by unfold NativeCCZRun.nodes; rw [h.jobs]

theorem otherRoot_rank (j : Roots R) (n : CCZTreeNode depth) :
    (T.literalForestNodeEquiv (h.otherRoot j,n)).val = (R.literalForestNodeEquiv (j,n)).val := by
  rw [T.literalForestNodeEquiv_val,R.literalForestNodeEquiv_val]
  rfl

/-- Uniform retained keys and unopened supplies determine the exact
masked native boundary comparison when the original past selections
and fresh controls are given by their genuine original frontiers. -/
theorem boundaryAgreement_of_frontiers
    (B D : TargetAcceptedLayout v depth ambient lam C)
    (hR : R.jobs = protocolPreparationJobs lam C) (hT : T.jobs = protocolPreparationJobs lam C)
    (hBR : B.roster = R.roster) (hDT : D.roster = T.roster)
    (member : Roots R → CCZPublicMembers depth) (other : Roots T → CCZPublicMembers depth)
    (keys : Roots R → MagicSource depth → RegisterKeys v 3) (otherKeys : Roots T → MagicSource depth → RegisterKeys v 3)
    (s t : NativeCCZKeyState v) (hPast : past ≤ R.nodes)
    (hs : R.OriginalCCZForestFrontier B hR member keys past s)
    (ht : T.OriginalCCZForestFrontier D hT other otherKeys past t)
    (hMember : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = other (h.otherRoot j) n)
    (hKeys : ∀ j p, p ∈ cczLiveSources (R.originalCCZTreePrefix past j) → keys j p = otherKeys (h.otherRoot j) p)
    (hFresh : ∀ j n, past ≤ (R.literalForestNodeEquiv (j,n)).val → ∀ a : CCZNodeAuxPacket,
      (R.originalCCZReplayBlock B hR j).originalPacketPad (.inr (n,a)) B.keyDigits =
        (T.originalCCZReplayBlock D hT (h.otherRoot j)).originalPacketPad (.inr (n,a)) D.keyDigits) :
    let old (j : Roots R) : CCZPublicMembers depth := cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    R.OriginalBoundaryAgreement T past (R.boundaryPadSlots past old) s t := by
  intro old
  have hControls : (s.forgetPrivateBefore (42*past)).controls = (t.forgetPrivateBefore (42*past)).controls := by
    apply NativeCCZKeyState.forgetPrivateBefore_controls_eq_of_nodes past R.nodes
      s t hs.valid.2.1 (h.nodes.symm ▸ ht.valid.2.1)
    · intro k hk i g
      obtain ⟨⟨j,n⟩,he⟩ := R.literalForestNodeEquiv.surjective ⟨k,hk.trans_le hPast⟩
      have hr : (R.literalForestNodeEquiv (j,n)).val = k := congrArg Fin.val he
      have hearly : (R.literalForestNodeEquiv (j,n)).val < past := hr.symm ▸ hk
      have ho : (T.literalForestNodeEquiv (h.otherRoot j,n)).val < past := (h.otherRoot_rank j n).symm ▸ hearly
      rw [← hr,R.literalForestNodeEquiv_val]
      exact (congrFun (congrFun (hs.usedMembers j n hearly) i) g).trans
        ((congrFun (congrFun (hMember j n hearly) i) g).trans
          (congrFun (congrFun (ht.usedMembers (h.otherRoot j) n ho) i) g).symm)
    · intro k hk hEnd i g
      obtain ⟨⟨j,n⟩,he⟩ := R.literalForestNodeEquiv.surjective ⟨k,hEnd⟩
      have hr : (R.literalForestNodeEquiv (j,n)).val = k := congrArg Fin.val he
      have ho : (T.literalForestNodeEquiv (h.otherRoot j,n)).val = k := (h.otherRoot_rank j n).trans hr
      exact (hr ▸ hs.unusedControl j n (hr.symm ▸ hk) i g).trans
        (ho ▸ ht.unusedControl (h.otherRoot j) n (ho.symm ▸ hk) i g).symm
  apply h.boundaryAgreement_of_live s t (hs.valid.1.trans ht.valid.1.symm) hControls
  · intro j p hp r
    have hPrefix : T.originalCCZTreePrefix past (h.otherRoot j) = R.originalCCZTreePrefix past j := rfl
    have hLeft : p.packet (old j) r = p.packet (member j) r := by
      cases p with
      | inl leaf => rfl
      | inr n =>
        have hDone := (R.mem_originalCCZTreePrefix past j n).mp (mem_cczLiveSources.mp hp).1
        exact congrArg (fun u => (Sum.inr (n,CCZNodeAuxPacket.retained u r) : CCZTreePacket depth)) (hs.usedMembers j n hDone)
    have hRight : p.packet (old j) r = p.packet (other (h.otherRoot j)) r := by
      cases p with
      | inl leaf => rfl
      | inr n =>
        have hDone := (R.mem_originalCCZTreePrefix past j n).mp (mem_cczLiveSources.mp hp).1
        exact congrArg (fun u => (Sum.inr (n,CCZNodeAuxPacket.retained u r) : CCZTreePacket depth))
          ((hs.usedMembers j n hDone).trans (hMember j n hDone))
    rw [← R.originalCCZReplayBlock_ledgerLivePad B hR hBR,← T.originalCCZReplayBlock_ledgerLivePad D hT hDT,hLeft]
    have hr := ht.livePads (h.otherRoot j) p (hPrefix.symm ▸ hp) r
    rw [← hLeft.symm.trans hRight] at hr
    exact (hs.livePads j p hp r).trans ((congrFun (hKeys j p hp) r).trans hr.symm)
  · intro j n hn a
    have hRank : past ≤ (R.literalForestNodeEquiv (j,n)).val := Nat.le_of_not_gt ((R.mem_originalCCZTreePrefix past j n).not.mp hn)
    rw [← R.originalCCZReplayBlock_ledgerLivePad B hR hBR,← T.originalCCZReplayBlock_ledgerLivePad D hT hDT]
    exact (hs.freshPads j n hRank a).trans ((hFresh j n hRank a).trans
      (ht.freshPads (h.otherRoot j) n ((h.otherRoot_rank j n).symm ▸ hRank) a).symm)

end SuffixGeometryOn
end QSampVerif.TriorthogonalCCZ.NativeCCZRun
