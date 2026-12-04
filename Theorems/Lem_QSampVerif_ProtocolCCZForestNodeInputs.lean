import Theorems.Lem_QSampVerif_ProtocolCCZForestFrontier

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

/-- The original state at a literal node boundary provides that
node's child inputs, fresh auxiliaries, and earlier control decisions. -/
theorem originalCCZForestFrontier_nodeInputs {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) (s : NativeCCZKeyState v) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    R.OriginalCCZForestFrontier B hJobs member keys k s →
    first+(cczTreeNodeOrdinal node).val < R.nodes ∧
    (∀ i r, P.liveTreePad B.keyDigits s (node.childPacket (member j) i r) = keys j (node.childSource i) r) ∧
    (∀ a, P.liveTreePad B.keyDigits s (.inr (node,a)) = P.originalPacketPad (.inr (node,a)) B.keyDigits) ∧
    (∀ i g, s.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some []) ∧
    (∀ n, (cczTreeNodeOrdinal n).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first s.verifierState n = member j n) := by
  intro k first P h
  have hRank : k = first+(cczTreeNodeOrdinal node).val := R.literalForestNodeEquiv_val j node
  refine ⟨hRank ▸ (R.literalForestNodeEquiv (j,node)).isLt,?_,h.freshPads j node le_rfl,?_,?_⟩
  · exact P.originalNode_childPads_of_frontier node (member j) B.keyDigits s (keys j)
      (R.originalCCZTreePrefix_next node (j := j)).1 (h.livePads j)
  · rw [← hRank]
    exact h.unusedControl j node le_rfl
  · intro n hn
    apply h.usedMembers
    rw [R.literalForestNodeEquiv_val,hRank]
    exact Nat.add_lt_add_left hn _

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
