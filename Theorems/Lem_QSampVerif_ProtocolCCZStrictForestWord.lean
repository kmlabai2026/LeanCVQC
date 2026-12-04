import Theorems.Lem_QSampVerif_ProtocolCCZStrictForestLedger
import Theorems.Lem_QSampVerif_ProtocolCCZPreparedPath
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralForestFold
import Theorems.Lem_QSampVerif_ProtocolCCZPaddedForestReports
import Theorems.Lem_QSampVerif_CCZNativeOriginalRawRender

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9400

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

/-- The injective encoding of each original strict node's complete
raw record at its actual shared workspace report width. -/
def originalNodeReportEmbedding {v reports : ℕ}
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Qubits reports) :=
  ⟨fun raw => originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell,
    originalNodePaddedReply_injective hUse hSyndrome hBell⟩

/-- A strict forest word has a complete original verifier trace, with
its literal padded replies and exact physical projector. -/
theorem originalCCZStrictForestWord {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hGates : 195*(3*7^v) ≤ gates) (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (raw : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (final : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → RegisterKeys v 42)
    (scalar : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → ℂ) :
    let chart := R.originalCCZReplayBlock B hJobs
    let aux (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) :=
      (chart j).originalPacketPad (.inr (n,a)) B.keyDigits
    let order (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :=
      R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
    let render := R.literalRenderForestReports (originalNodeReportEmbedding hUse hSyndrome hBell) raw
    (∀ j l r, keys j (.inl l) r = (chart j).originalPacketPad (.inl (l,r)) B.keyDigits) →
    (∀ j n r, keys j (.inr n) r = final j n (firstCandidateAddress r)) →
    (∀ j n, Nonempty (OriginalNodeLiteralInputs n (member j) split tracks R.π (order j n) (aux j n)
      (fun i => keys j (n.childSource i)) (raw j n) (final j n) (scalar j n)
      (originalNodeDecodedCandidates split tracks R.π (order j n) (aux j n) (fun i => keys j (n.childSource i)) (raw j n).1))) →
    ∃ (trace : ℕ → NativeCCZKeyState v) (record : Fin R.horizon → SharedEvalRecord ambient gates reports),
      trace 0 = NativeCCZKeyState.initial ambient R.nodes ∧
      R.OriginalCCZForestFrontier B hJobs member keys R.nodes (trace R.horizon) ∧
      (∀ r : Fin R.horizon, R.advance split tracks r.val (List.ofFn (render r)) (trace r.val) = some (trace (r.val+1))) ∧
      (∀ r : Fin R.horizon, (record r).reply = render r ∧
        R.command split tracks r.val gates reports r.isLt (trace r.val) = evalProgram ambient gates reports (record r).circuit (record r).dataFits) ∧
      ∀ ψ, (List.ofFn record).foldl sharedEvalCoreStep ψ =
        (List.finRange (cczRootJobIndices R.jobs).length).foldl (fun φ j =>
          (cczTreeNodeOrder depth).foldl (fun q n =>
            (chart j).projectPlacedNode n (member j) split tracks (raw j n).1 (raw j n).2.1 (raw j n).2.2 q) φ) ψ := by
  intro chart aux order render hLeaf hKept hLiteralInputs
  obtain ⟨boundary,path,records,hInit,hFinal,hGlue,hRecords⟩ := R.originalCCZStrictForestLedger B hJobs hRoster split tracks
    hGates hUse hSyndrome hBell raw member keys final scalar hLeaf hKept hLiteralInputs
  let flat := (R.literalNodeReplyTable (SharedEvalRecord ambient gates reports)).symm records
  have hFlat (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) (k : Fin cczDistillationNodeRounds) :
      flat (finProdFinEquiv (R.literalForestNodeEquiv (j,n),k)) = records (R.literalForestNodeEquiv (j,n)) k :=
    congrFun (congrFun ((R.literalNodeReplyTable _).apply_symm_apply records) _) _
  have hReply (r : Fin R.horizon) : (flat r).reply = render r := by
    obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv : Fin R.nodes × Fin cczDistillationNodeRounds ≃ Fin R.horizon).surjective r
    obtain ⟨⟨j,n⟩,rfl⟩ := R.literalForestNodeEquiv.surjective i
    let pad := originalNodeReportEmbedding hUse hSyndrome hBell
    have hRender := R.literalRenderForestReports_at pad raw j n k
    exact (congrArg SharedEvalRecord.reply (hFlat j n k)).trans (((hRecords j n).1 k).2.1.trans hRender.symm)
  obtain ⟨trace,hStart,hEnd,hCommands⟩ := R.literalPreparedPath B hJobs hRoster split tracks boundary path records hGlue
    (fun j n k => ⟨((hRecords j n).1 k).1,((hRecords j n).1 k).2.2⟩)
  have hDone : R.OriginalCCZForestFrontier B hJobs member keys R.nodes (trace R.horizon) := hEnd.symm ▸ hFinal
  refine ⟨trace,flat,hStart.trans hInit,hDone,?_,fun r => ⟨hReply r,(hCommands r).2⟩,?_⟩
  · intro r
    rw [← hReply r]
    exact (hCommands r).1
  · exact R.literalForestRecordFold records _ (fun j n ψ => (hRecords j n).2 ψ)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
