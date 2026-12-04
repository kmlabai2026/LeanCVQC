import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReverse
import Theorems.Lem_QSampVerif_ProtocolCCZForestNodeInputs
import Theorems.Lem_QSampVerif_ProtocolCCZForestFrontierStep
import Theorems.Lem_QSampVerif_ProtocolCCZPreparedNodeClock

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout NativeFixedTranscript
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds

/-- The original authenticated reply table at one physical node of the
root-major, child-first CCZ schedule. -/
noncomputable def acceptedNodeClippedReplies {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (start cap : ℕ) (tr : Transcript) (j : Fin (cczRootJobIndices R.jobs).length)
    (node : CCZTreeNode depth) (k : Fin Rounds) : Str :=
  (((tr[start+((R.literalForestNodeEquiv (j,node)).val*Rounds+k.val)]?).map Prod.snd).getD []).take cap

/-- Every accepted original CCZ forest has the strict mathematical
records from the very same clipped verifier replies. Each node uses
its actual children and installs its retained output pad in the
original ledger. -/
theorem acceptedForest_recoverOriginal {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ) (tr : Transcript) (hTime : start+R.horizon ≤ tr.length) (last : NativeCCZKeyState v)
    (hAccept : R.stateAt split tracks start cap (tr.take (start+R.horizon)) = some last) :
    let member (j : Fin (cczRootJobIndices R.jobs).length) : CCZPublicMembers depth :=
      cczStateMembers (j.val*cczDistillationNodes depth) last.verifierState
    ∃ (trace : ℕ → NativeCCZKeyState v)
      (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3),
      trace R.horizon = last ∧
      (∀ k ≤ R.horizon, R.stateAt split tracks start cap (tr.take (start+k)) = some (trace k)) ∧
      (∀ k ≤ R.nodes, R.OriginalCCZForestFrontier B hJobs member keys k (trace (k*Rounds))) ∧
      (∀ j l r, keys j (.inl l) r = (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits) ∧
      ∀ j node,
        let P := R.originalCCZReplayBlock B hJobs j
        let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
        let order (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
        let raw := originalNodeClippedRecord v (R.acceptedNodeClippedReplies start cap tr j node)
        ∃ (decoded : Fin 14 → UseDecodedRecord) (z : RegisterKeys v 42 × ℂ),
          Nonempty (OriginalNodeLiteralInputs node (member j) split tracks R.π order K (fun i => keys j (node.childSource i))
            raw z.1 z.2 decoded) ∧
          ∀ r : Fin 3, keys j (.inr node) r = z.1 (firstCandidateAddress r) := by
  intro member
  obtain ⟨trace,hInit,hLast,hAt,hStep⟩ := R.stateAt_literal_acceptedTrajectory split tracks start cap R.horizon tr
    hTime le_rfl last hAccept
  let rank (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) := R.literalForestNodeEquiv (j,node)
  let first (j : Fin (cczRootJobIndices R.jobs).length) := j.val*cczDistillationNodes depth
  let state (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) (k : Fin (Rounds+1)) :=
    trace ((rank j node).val*Rounds+k.val)
  let keys (j : Fin (cczRootJobIndices R.jobs).length) (source : MagicSource depth) : RegisterKeys v 3 :=
    let P := R.originalCCZReplayBlock B hJobs j
    match source with
    | .inl l => fun r => P.originalPacketPad (.inl (l,r)) B.keyDigits
    | .inr n => fun r => P.liveTreePad B.keyDigits (state j n 154) (n.retainedPacket (member j) r)
  have hLeaf (j) (l) (r : Fin 3) : keys j (.inl l) r =
    (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits := rfl
  have hEnd (j) (n) : state j n 154 = trace (((rank j n).val+1)*Rounds) := by
    change trace ((rank j n).val*Rounds+Rounds) = _
    rw [Nat.succ_mul]
  have hRank (j) (n) : (rank j n).val = first j+(cczTreeNodeOrdinal n).val := R.literalForestNodeEquiv_val j n
  have hFinished (j) (n) : cczStateMembers (first j) (state j n 154).verifierState n = member j n := by
    let t := ((rank j n).val+1)*Rounds
    have ht : t ≤ R.horizon := Nat.mul_le_mul_right _ (rank j n).isLt
    funext i g
    have hArrived : cczControlSignalAt (rank j n).val i g < t := by
      rw [cczControlSignalAt,show t = (rank j n).val*Rounds+Rounds by dsimp [t]; rw [Nat.succ_mul]]
      apply Nat.add_lt_add_left
      have hi := i.isLt
      have hg := (nativeCCZControlReportIndex g).isLt
      unfold cczMemberSignalRound
      change 1+10*i.val+(nativeCCZControlReportIndex g).val < 154
      omega
    have h := R.stateAt_member_of_final split tracks start cap R.horizon t tr hTime le_rfl ht
      (trace t) last (hAt t ht) hAccept (rank j n).val i g
    rw [if_pos hArrived,hRank j n] at h
    rw [show state j n 154 = trace t from hEnd j n]
    exact h
  let frontier (k : ℕ) := R.OriginalCCZForestFrontier B hJobs member keys k (trace (k*Rounds))
  let recovered (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) :=
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (n,p)) B.keyDigits
    let order (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
    let raw := originalNodeClippedRecord v (R.acceptedNodeClippedReplies start cap tr j n)
    ∃ (decoded : Fin 14 → UseDecodedRecord) (z : RegisterKeys v 42 × ℂ),
      Nonempty (OriginalNodeLiteralInputs n (member j) split tracks R.π order K (fun i => keys j (n.childSource i))
        raw z.1 z.2 decoded) ∧
      ∀ r : Fin 3, keys j (.inr n) r = z.1 (firstCandidateAddress r)
  have next (j) (n) (hFrontier : frontier (rank j n).val) : frontier ((rank j n).val+1) ∧ recovered j n := by
    let P := R.originalCCZReplayBlock B hJobs j
    let raw := R.acceptedNodeClippedReplies start cap tr j n
    obtain ⟨hBound,hChild,hFresh,hCells,hEarlier⟩ := R.originalCCZForestFrontier_nodeInputs B hJobs member keys j n
      (state j n 0) hFrontier
    have hLocal (k : Fin Rounds) : P.roundAdvance split tracks n (first j) R.π R.orders B.keyDigits k
        (raw k) (state j n k.castSucc) = some (state j n k.succ) := by
      let clock := (rank j n).val*Rounds+k.val
      let r : Fin R.horizon := finProdFinEquiv (rank j n,k)
      have hr : r.val = clock := by
        change k.val+Rounds*(rank j n).val = _
        unfold clock
        ac_rfl
      have hf : clock < R.horizon := hr ▸ r.isLt
      have he := (R.literalPreparedNodeRound B hJobs hRoster split tracks j n k (raw k) (state j n k.castSucc) B.keyDigits).1
      have hActual := (hStep clock hf).1
      change R.advance split tracks r.val (raw k) (state j n k.castSucc) =
        P.roundAdvance split tracks n (first j) R.π R.orders B.keyDigits k (raw k) (state j n k.castSucc) at he
      rw [hr] at he
      change R.advance split tracks clock (raw k) (state j n k.castSucc) = some (trace (clock+1)) at hActual
      exact he.symm.trans hActual
    obtain ⟨_,_,_,hValid,hPad,hControl,hAway,decoded,z,hRecords,hKept⟩ :=
      P.literalNode_recoverOriginal split tracks n (member j) (first j) hBound R.π R.orders B.keyDigits raw (state j n)
        (fun i => keys j (n.childSource i)) hFrontier.valid hChild hFresh hCells hEarlier (hFinished j n) hLocal
    have hRetained : ∀ r : Fin 3, P.liveTreePad B.keyDigits (state j n 154) (n.retainedPacket (member j) r) = keys j (.inr n) r := by
      intro r
      rfl
    have hControl' (a : ℕ) (ha : ∀ i g, a ≠ NativeCCZVerifierState.controlIndex (rank j n).val i g) :
        (state j n 154).controls[a]? = (state j n 0).controls[a]? :=
      hControl a (fun i g => hRank j n ▸ ha i g)
    have hNext := R.originalCCZForestFrontier_step B hJobs member keys hRoster j n (state j n 0) (state j n 154)
      hFrontier hValid (hFinished j n) hRetained hAway hPad hControl'
    rw [hEnd] at hNext
    exact ⟨hNext,decoded,z,hRecords,hKept⟩
  have hAll (k : ℕ) (hk : k ≤ R.nodes) : frontier k := by
    induction k with
    | zero =>
      change R.OriginalCCZForestFrontier B hJobs member keys 0 (trace 0)
      rw [hInit]
      exact R.originalCCZForestFrontier_initial B hJobs member keys hLeaf
    | succ k ih =>
      obtain ⟨⟨j,n⟩,he⟩ := R.literalForestNodeEquiv.surjective ⟨k,hk⟩
      have hr : (rank j n).val = k := congrArg Fin.val he
      exact hr ▸ (next j n (hr.symm ▸ ih (Nat.le_of_succ_le hk))).1
  exact ⟨trace,keys,hLast,hAt,hAll,hLeaf,fun j n => (next j n (hAll _ (rank j n).isLt.le)).2⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
