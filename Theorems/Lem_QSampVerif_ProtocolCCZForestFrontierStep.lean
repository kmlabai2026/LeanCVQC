import Theorems.Lem_QSampVerif_ProtocolCCZForestFrontier
import Theorems.Lem_QSampVerif_CCZNativeTreeRootFactor

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 9600

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun v depth ambient)
variable (B : TargetAcceptedLayout v depth ambient lam C) (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
variable (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)

/-- Update the actual CCZ pad ledger across one complete physical node. -/
theorem originalCCZForestFrontier_step (hRoster : B.roster = R.roster)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (s t : NativeCCZKeyState v) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    R.OriginalCCZForestFrontier B hJobs member keys k s → t.Valid ambient R.nodes →
    cczStateMembers (j.val*cczDistillationNodes depth) t.verifierState node = member j node →
    (∀ r : Fin 3, P.liveTreePad B.keyDigits t (node.retainedPacket (member j) r) = keys j (.inr node) r) →
    (∀ a, a ∉ node.honestNodePackets (member j) → P.liveTreePad B.keyDigits t a = P.liveTreePad B.keyDigits s a) →
    (∀ w : Fin ambient, w ∉ Set.range P.place → t.pads[w.val]? = s.pads[w.val]?) →
    (∀ a, (∀ i g, a ≠ NativeCCZVerifierState.controlIndex k i g) → t.controls[a]? = s.controls[a]?) →
    R.OriginalCCZForestFrontier B hJobs member keys (k+1) t := by
  intro k P hState hValid hSelected hKept hLocal hOutside hControl
  let rank (q : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) := (R.literalForestNodeEquiv (q,n)).val
  have hRank (q : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) :
      rank q n = q.val*cczDistillationNodes depth+(cczTreeNodeOrdinal n).val :=
    R.literalForestNodeEquiv_val q n
  have hOtherPad (q : Fin (cczRootJobIndices R.jobs).length) (hne : q ≠ j) (a : CCZTreePacket depth) :
      (R.originalCCZReplayBlock B hJobs q).liveTreePad B.keyDigits t a =
        (R.originalCCZReplayBlock B hJobs q).liveTreePad B.keyDigits s a :=
    P.originalNode_otherRoot_liveTreePad (R.originalCCZReplayBlock B hJobs q)
      (R.originalCCZReplayBlock_disjoint B hJobs hRoster (Ne.symm hne)) B.keyDigits s t hOutside a
  have hPrefix := R.originalCCZTreePrefix_next node (j := j)
  refine ⟨hValid,?_,?_,?_,?_⟩
  · intro q n hn
    change rank q n < k+1 at hn
    by_cases he : rank q n = k
    · have hPair := R.literalForestNodeEquiv.injective (Fin.ext he)
      have hq : q = j := congrArg Prod.fst hPair
      have hn' : n = node := congrArg Prod.snd hPair
      subst q n
      exact hSelected
    · have hOld : rank q n < k := by omega
      exact (originalNode_otherMembers_eq s t k (q.val*cczDistillationNodes depth) hControl n
        (fun eq => he ((hRank q n).trans eq))).trans (hState.usedMembers q n hOld)
  · intro q n hn i g
    change k+1 ≤ rank q n at hn
    have hNe : rank q n ≠ k := by omega
    have hOld : k ≤ rank q n := by omega
    exact (hControl _ (fun a d => originalNode_controlIndex_ne hNe i a g d)).trans
      (hState.unusedControl q n hOld i g)
  · intro q n hn a
    change k+1 ≤ rank q n at hn
    have hPrev : k ≤ rank q n := by omega
    refine Eq.trans ?_ (hState.freshPads q n hPrev a)
    by_cases hq : q = j
    · subst q
      have hLater : (cczTreeNodeOrdinal node).val < (cczTreeNodeOrdinal n).val := by
        have hCurrent := hRank j node
        change k = _ at hCurrent
        rw [hRank] at hn
        omega
      exact (P.originalNode_preserves_frontier node (member j) B.keyDigits s t hPrefix.1 hLocal).1 n hLater a
    · exact hOtherPad q hq _
  · intro q source hs r
    by_cases hq : q = j
    · subst q
      rw [hPrefix.2] at hs
      exact P.originalNode_updates_live_frontier node (member j) B.keyDigits s t (keys j)
        hPrefix.1 (hState.livePads j) hKept hLocal source hs r
    · rw [R.originalCCZTreePrefix_other hq node] at hs
      exact (hOtherPad q hq _).trans (hState.livePads q source hs r)

/-- A completed ledger provides the original selected root members and
the retained pad required by the target's frozen CCZ resource. -/
theorem originalCCZForestFrontier_root (hDepth : 0 < depth) (s : NativeCCZKeyState v)
    (hState : R.OriginalCCZForestFrontier B hJobs member keys R.nodes s)
    (j : Fin (cczRootJobIndices R.jobs).length) :
    member j (cczTreeRoot hDepth) = cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState (cczTreeRoot hDepth) ∧
    ∀ r : Fin 3,
      (R.originalCCZReplayBlock B hJobs j).liveTreePad B.keyDigits s ((cczTreeRoot hDepth).retainedPacket (member j) r) =
        keys j (.inr (cczTreeRoot hDepth)) r := by
  refine ⟨(hState.usedMembers j _ (R.literalForestNodeEquiv (j,cczTreeRoot hDepth)).isLt).symm,?_⟩
  intro r
  let source : MagicSource depth := .inr (cczTreeRoot hDepth)
  have hLength : (cczTreeNodeOrder depth).length ≤ R.nodes-j.val*cczDistillationNodes depth := by
    have hEnd := Nat.mul_le_mul_right (cczDistillationNodes depth) j.isLt
    rw [Nat.succ_mul] at hEnd
    change j.val*cczDistillationNodes depth+cczDistillationNodes depth ≤ R.nodes at hEnd
    rw [cczTreeNodeOrder_length]
    change cczDistillationNodes depth ≤ _
    omega
  have hSource : source ∈ cczLiveSources (R.originalCCZTreePrefix R.nodes j) := by
    unfold originalCCZTreePrefix
    rw [List.take_of_length_le hLength,cczLiveSources_root hDepth]
    exact Finset.mem_singleton_self _
  exact hState.livePads j source hSource r

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
