import Theorems.Lem_QSampVerif_ProtocolCCZStrictForestModels
import Theorems.Lem_QSampVerif_ProtocolCCZStrictForestWord
import Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralInputs

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

/-- Replay a strict raw forest on the original accepted chart. The local models
certify the same projected records as the chronological verifier trace. -/
theorem originalCCZStrictWord_fromRaw {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hGates : 195*(3*7^v) ≤ gates) (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (raw : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) :
    let roots := Fin (cczRootJobIndices R.jobs).length
    let chart := R.originalCCZReplayBlock B hJobs
    let aux (j : roots) (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) := (chart j).originalPacketPad (.inr (n,a)) B.keyDigits
    let order (j : roots) (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :=
      R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
    let leaf (j : roots) (l : Fin (14^depth)) (r : Fin 3) := (chart j).originalPacketPad (.inl (l,r)) B.keyDigits
    let render := R.literalRenderForestReports (originalNodeReportEmbedding hUse hSyndrome hBell) raw
    R.OriginalForestReportsStrict split tracks aux order leaf raw →
    ∃ (member : roots → CCZPublicMembers depth)
      (model : ∀ (j : roots) (n : CCZTreeNode depth), HonestPlacedNodeReplay (v := v) n (member j) split tracks R.π)
      (trace : ℕ → NativeCCZKeyState v) (record : Fin R.horizon → SharedEvalRecord ambient gates reports),
    let keys j := treeSourceKeys (member j) split tracks R.π (model j) (leaf j)
    (∀ j n, (model j n).useRaw = (raw j n).1 ∧ (model j n).syndromeRaw = (raw j n).2.1 ∧
      (model j n).decoderRaw = (raw j n).2.2) ∧
    (∀ j n i, childInitialKeys n (member j) split tracks R.π (model j n) i = keys j (n.childSource i)) ∧
    (∀ j n, OriginalNodeReplayMatches split tracks R.π n (member j) (aux j n)
      (originalTreeChildKeys split tracks R.π (aux j) (order j) (leaf j) (raw j) n) (order j n) (raw j n) (model j n)) ∧
    trace 0 = NativeCCZKeyState.initial ambient R.nodes ∧
    R.OriginalCCZForestFrontier B hJobs member keys R.nodes (trace R.horizon) ∧
    (∀ r : Fin R.horizon, R.advance split tracks r.val (List.ofFn (render r)) (trace r.val) = some (trace (r.val+1))) ∧
    (∀ r : Fin R.horizon, (record r).reply = render r ∧
      R.command split tracks r.val gates reports r.isLt (trace r.val) = evalProgram ambient gates reports (record r).circuit (record r).dataFits) ∧
    ∀ ψ, (List.ofFn record).foldl sharedEvalCoreStep ψ =
      (List.finRange (cczRootJobIndices R.jobs).length).foldl (fun φ j =>
        (cczTreeNodeOrder depth).foldl (fun q n =>
          (chart j).projectPlacedNode n (member j) split tracks (raw j n).1 (raw j n).2.1 (raw j n).2.2 q) φ) ψ := by
  intro roots chart aux order leaf render hValid
  obtain ⟨member,model,hLocal,hRaw,hChildren,hMatch⟩ := R.originalCCZStrictForestModels B hJobs split tracks raw hValid
  let keys (j : roots) := treeSourceKeys (member j) split tracks R.π (model j) (leaf j)
  have hLiteralInputs (j : roots) (n : CCZTreeNode depth) :
      Nonempty (OriginalNodeLiteralInputs n (member j) split tracks R.π (order j n) (aux j n)
        (fun i => keys j (n.childSource i)) (raw j n) (model j n).final (model j n).decoderScalar
        (originalNodeDecodedCandidates split tracks R.π (order j n) (aux j n) (fun i => keys j (n.childSource i)) (raw j n).1)) := by
    let inputs (i : Fin 14) := keys j (n.childSource i)
    have hCert : OriginalNodeReplayMatches split tracks R.π n (member j) (aux j n) inputs (order j n) (raw j n) (model j n) :=
      (hMatch j n).transport_child inputs (hChildren j n)
    have hStrict : OriginalNodeStrictReplayAt split tracks R.π (order j n) (aux j n) inputs n (raw j n) :=
      (originalNodeStrictResult_isSome split tracks R.π (order j n) (aux j n) inputs n (raw j n)).mp
        (congrArg Option.isSome (hLocal j n))
    exact originalNodeLiteralInputs_of_decoder n (member j) split tracks R.π (order j n) (aux j n) inputs
      (raw j n) (model j n).final (model j n).decoderScalar hStrict hCert.members hCert.decode_eq
  obtain ⟨trace,record,hInitial,hFinal,hAdvance,hCommands,hFold⟩ := R.originalCCZStrictForestWord B hJobs hRoster split tracks
    hGates hUse hSyndrome hBell raw member keys (fun j n => (model j n).final) (fun j n => (model j n).decoderScalar)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hLiteralInputs
  exact ⟨member,model,trace,record,fun j n => ⟨(hRaw j n).1,(hRaw j n).2.1,(hRaw j n).2.2.1⟩,
    hChildren,hMatch,hInitial,hFinal,hAdvance,hCommands,hFold⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
