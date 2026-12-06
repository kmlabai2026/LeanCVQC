import Theorems.Lem_QSampVerif_ProtocolCCZAcceptedForest
import Theorems.Lem_QSampVerif_CCZNativeOriginalClippedNodeReports

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

private abbrev Rounds := cczDistillationNodeRounds

/-- Install the strict original local path at any already admitted Section 10
boundary. The retained controller reads the same original complete transcript. -/
theorem stateAt_literalPreparedNodePath {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start cap : ℕ)
    (tr : Transcript) (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (seed : NativeCCZKeyState v) (final : RegisterKeys v 42) :
    let rank := R.literalForestNodeEquiv (j,node)
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let raw := R.acceptedNodeClippedReplies start cap tr j node
    start+(rank.val+1)*Rounds ≤ tr.length →
    R.stateAt split tracks start cap (tr.take (start+rank.val*Rounds)) = some seed →
    ∀ path : P.HonestCCZNodeLiteralPath node member first B.keyDigits
      (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final,
      ∀ k : Fin (Rounds+1), R.stateAt split tracks start cap (tr.take (start+rank.val*Rounds+k.val)) = some (path.state k) := by
  intro rank first P raw hLength hSeed path k
  induction k using Fin.induction with
  | zero =>
    rw [path.start_eq]
    exact hSeed
  | succ k ih =>
    let clock := rank.val*Rounds+k.val
    let r : Fin R.horizon := finProdFinEquiv (rank,k)
    have hr : r.val = clock := by
      change k.val+Rounds*rank.val = _
      unfold clock
      ac_rfl
    have hf : clock < R.horizon := hr ▸ r.isLt
    have hTime : start+clock+1 ≤ tr.length := by
      have hFit := Nat.succ_le_of_lt k.isLt
      rw [Nat.succ_mul] at hLength
      unfold clock
      omega
    have hLocal := (R.literalPreparedNodeRound B hJobs hRoster split tracks j node k (raw k) (path.state k.castSucc) B.keyDigits).1
    change R.advance split tracks r.val (raw k) (path.state k.castSucc) =
      P.roundAdvance split tracks node first R.π R.orders B.keyDigits k (raw k) (path.state k.castSucc) at hLocal
    rw [hr] at hLocal
    have hRaw : ((((tr[start+clock]?).map Prod.snd).getD []).take cap) = raw k := rfl
    have hAt : R.stateAt split tracks start cap (tr.take (start+clock+1)) = some (path.state k.succ) := by
      rw [R.stateAt_literal_next split tracks start cap clock tr hTime hf]
      have hPrev : R.stateAt split tracks start cap (tr.take (start+clock)) = some (path.state k.castSucc) := by
        change R.stateAt split tracks start cap (tr.take (start+(rank.val*Rounds+k.val))) = _
        rw [← Nat.add_assoc]
        exact ih
      rw [hPrev,Option.bind_some,hRaw,hLocal]
      exact path.step k
    rw [show start+rank.val*Rounds+(k.succ).val = start+clock+1 by
      change start+rank.val*Rounds+(k.val+1) = start+(rank.val*Rounds+k.val)+1
      omega]
    exact hAt

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
