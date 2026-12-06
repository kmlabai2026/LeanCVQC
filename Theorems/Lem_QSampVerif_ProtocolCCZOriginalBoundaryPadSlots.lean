import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixState
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixFrontierPads
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlClock
import Theorems.Lem_QSampVerif_ProtocolCCZForestFrontier

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9900
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

/-- Completed original nodes are precisely the root-major ledger prefix. -/
theorem mem_originalCCZTreePrefix (past : ℕ) (j : Roots R) (node : CCZTreeNode depth) :
    node ∈ R.originalCCZTreePrefix past j ↔ (R.literalForestNodeEquiv (j,node)).val < past := by
  rw [R.literalForestNodeEquiv_val]
  let first := j.val*cczDistillationNodes depth
  let rows := cczTreeNodeOrder depth
  change node ∈ rows.take (past-first) ↔ first+(cczTreeNodeOrdinal node).val < past
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    have hCut : i < past-first := by rw [List.length_take] at hi; omega
    have hRow : i < rows.length := by rw [List.length_take] at hi; omega
    have hk : rows[i]'hRow = node := by simpa only [List.getElem_take] using he
    have ho : (cczTreeNodeOrdinal node).val = i :=
      (congrArg (fun x => rows.idxOf x) hk).symm.trans ((cczTreeNodeOrder_nodup depth).idxOf_getElem i hRow)
    rw [ho]
    omega
  · intro h
    let i := (cczTreeNodeOrdinal node).val
    have hRow : i < rows.length := (cczTreeNodeOrdinal node).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
    have hCut : i < (rows.take (past-first)).length := by rw [List.length_take]; omega
    exact List.mem_iff_getElem.mpr ⟨i,hCut,List.getElem_take.trans (cczTreeNodeOrdinal_at node)⟩

/-- The native packet slots still live at one completed-node boundary, together with all
later-node slots under the already fixed earlier member selections. -/
def boundaryPadSlots (past : ℕ) (old : Roots R → CCZPublicMembers depth) : Set ℕ :=
  {w | ∃ (j : Roots R) (source : MagicSource depth) (r : Fin 3), source ∈ cczLiveSources (R.originalCCZTreePrefix past j) ∧
    R.ledgerPadSlot (j,source.packet (old j) r) = w} ∪
  {w | ∃ (j : Roots R) (node : CCZTreeNode depth) (_hNode : node ∉ R.originalCCZTreePrefix past j)
    (member : CCZPublicMembers depth) (_hMember : ∀ n ∈ R.originalCCZTreePrefix past j, member n = old j n)
    (a : CCZTreePacket depth) (_hPacket : a ∈ node.honestNodePackets member), R.ledgerPadSlot (j,a) = w}

private theorem roundRoot_node_rank (clock : ℕ) (h : clock < R.horizon) :
    (R.literalForestNodeEquiv (R.roundRoot clock h,R.nodeAt clock h)).val = clock/Rounds := by
  rw [R.literalForestNodeEquiv_val,R.nodeAt_ordinal]
  change clock/Rounds/cczDistillationNodes depth*cczDistillationNodes depth+clock/Rounds%cczDistillationNodes depth = clock/Rounds
  rw [Nat.mul_comm (clock/Rounds/cczDistillationNodes depth)]
  exact Nat.div_add_mod _ _

/-- Completed original control cells determine the same physical member choices at every later admitted prefix. -/
theorem stateAt_completedMembers (past clock cap offset : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (tr : Transcript) (s t : NativeCCZKeyState v) (hTime : offset+clock ≤ tr.length)
    (hHorizon : clock ≤ R.horizon) (hAfter : past*Rounds ≤ clock)
    (hs : R.stateAt split tracks offset cap (tr.take (offset+past*Rounds)) = some s)
    (ht : R.stateAt split tracks offset cap (tr.take (offset+clock)) = some t)
    (j : Roots R) (n : CCZTreeNode depth) (hn : n ∈ R.originalCCZTreePrefix past j) :
    cczStateMembers (j.val*cczDistillationNodes depth) t.verifierState n =
      cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState n := by
  have hOrdinal := (R.mem_originalCCZTreePrefix past j n).1 hn
  rw [R.literalForestNodeEquiv_val] at hOrdinal
  let rank := j.val*cczDistillationNodes depth+(cczTreeNodeOrdinal n).val
  funext i g
  have hSignal : cczControlSignalAt rank i g < past*Rounds := by
    have hIndex := (nativeCCZControlReportIndex g).isLt
    have hi := i.isLt
    change rank*154+(1+10*i.val+(nativeCCZControlReportIndex g).val) < past*154
    change rank < past at hOrdinal
    omega
  exact (R.stateAt_member_of_final split tracks offset cap clock (past*Rounds) tr hTime hHorizon hAfter s t
    hs ht rank i g).trans (if_pos hSignal) |>.symm

/-- An admitted later prefix preserves all literal member choices already disclosed
at the start of the suffix. Its actual round only accesses the boundary's live slots. -/
theorem boundaryPadSlots_coversRound (past clock cap offset : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (tr : Transcript) (s t : NativeCCZKeyState v) (hTime : offset+clock ≤ tr.length)
    (hAfter : past*Rounds ≤ clock)
    (hs : R.stateAt split tracks offset cap (tr.take (offset+past*Rounds)) = some s)
    (ht : R.stateAt split tracks offset cap (tr.take (offset+clock)) = some t) :
    let old (j : Roots R) : CCZPublicMembers depth := cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    R.coversRoundPadSlots (R.boundaryPadSlots past old) clock t := by
  intro old hr
  let j := R.roundRoot clock hr
  let curr : CCZPublicMembers depth := cczStateMembers (j.val*cczDistillationNodes depth) t.verifierState
  let node := R.nodeAt clock hr
  change ∀ a ∈ node.honestNodePackets curr, R.ledgerPadSlot (j,a) ∈ R.boundaryPadSlots past old
  intro a ha
  have hRank : past ≤ (R.literalForestNodeEquiv (j,node)).val := by
    rw [R.roundRoot_node_rank clock hr]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < Rounds)).2 hAfter
  have hNew : node ∉ R.originalCCZTreePrefix past j := fun hn => Nat.not_lt_of_ge hRank ((R.mem_originalCCZTreePrefix past j node).1 hn)
  apply Set.mem_union_right
  exact ⟨j,node,hNew,curr,R.stateAt_completedMembers past clock cap offset split tracks tr s t hTime hr.le hAfter hs ht j,a,ha,rfl⟩

/-- The eventual target's live original magic root is still in the boundary pad set. -/
theorem boundaryPadSlots_targetRoot (past : ℕ) (old : Roots R → CCZPublicMembers depth)
    (j : Roots R) (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (hMember : ∀ n ∈ R.originalCCZTreePrefix past j, member n = old j n) (r : Fin 3) :
    let root := cczTreeRoot hDepth
    R.ledgerPadSlot (j,root.retainedPacket member r) ∈ R.boundaryPadSlots past old := by
  intro root
  let done := R.originalCCZTreePrefix past j
  by_cases hDone : root ∈ done
  · have hLive : (Sum.inr root : MagicSource depth) ∈ cczLiveSources done := by
      refine mem_cczLiveSources.mpr ⟨hDone,?_⟩
      intro n hn hChild
      obtain ⟨i,hi⟩ := CCZTreeNode.mem_childSources.mp hChild
      have hDepth := CCZTreeNode.childInternal_level hi
      change 0 = n.1.val+1 at hDepth
      omega
    have he : root.retainedPacket (old j) r = root.retainedPacket member r :=
      congrArg (fun m => (Sum.inr (root,CCZNodeAuxPacket.retained m r) : CCZTreePacket depth)) (hMember root hDone).symm
    apply Set.mem_union_left
    exact ⟨j,.inr root,r,hLive,congrArg (fun q => R.ledgerPadSlot (j,q)) he⟩
  · apply Set.mem_union_right
    exact ⟨j,root,hDone,member,hMember,root.retainedPacket member r,root.owned_mem_honestNodePackets member _,rfl⟩

end
end QSampVerif.TriorthogonalCCZ.NativeCCZRun
