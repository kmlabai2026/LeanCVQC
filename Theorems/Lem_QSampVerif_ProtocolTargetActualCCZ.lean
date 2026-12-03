import Theorems.Lem_QSampVerif_ProtocolTargetCCZBoundaryState
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedWeight
import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestTranscript
import Theorems.Lem_QSampVerif_ProtocolTargetHonestViewClock
import Theorems.Lem_QSampVerif_ProtocolFourDistillationBase

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection Distillation NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical
attribute [local irreducible] protocolScale

/-- A strict ten-cut CCZ report advances the original bounded verifier
table and the original encoded physical state together. -/
theorem targetActualCCZ_successor
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) (hCap : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past tr : List (Str × Str))
    (i : Fin (compiledTargetWord lam C).length) (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2))
    (first offsetBits base height : ℕ) (roster : List Str) (incoming : Fin 6 → Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let start := clock x+targetReadGateStart lam C i.val
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let current (history : List (Str × Str)) (n : ℕ) :=
      let view := V.view x tape history
      (targetLiveCompiledInstructions lam C n (tup [context view,retained view])).foldl (targetLiveAdvance advance) (some (seed view))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v),
      B.perm = flatTrapPermutation run.π → run.roster = B.roster → run.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ history, past <+: history →
        run.stateAt split tracks first (V.msgBound x) history = some state ∧
        retained (V.view x tape history) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape history) = tup [wireList (List.ofFn (flatTrapPermutation run.π)),tup run.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      past.length = start → past <+: tr → tr.length = start+10 →
      ∀ (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
        (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
        (old : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
        (resource : Fin (compiledTargetWord lam C).length → QState ambient)
        (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
        (R : TargetCCZAuxiliaryBank v base height roster) (G : TargetCCZInjectionGeometry R incoming ambient)
        (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
        (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord) (φ : QState ambient),
        let view := V.view x tape tr
        let live := chart.rows B.place old
        let chosen := orderedNativeUseMembers (useDecodedBit decoded.2.2) order
        let original := targetCCZSelectedOriginalPads G fallback tracks chosen keys
        let hCount (s : Fin 10) := (Nat.mul_le_mul_right (3*7^v) (cczUseReadWord_bound s)).trans (protocolTargetSlots_fit lam C).2
        let hGates (s : Fin 10) := (Nat.mul_le_mul_right (3*7^v) (cczUseReadGateWord_bound s)).trans (protocolTargetSlots_fit lam C).1
        let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
        let rows := tup (List.ofFn incoming)
        let origins := tup (List.ofFn fun r => (fallback r).code)
        let req := targetCCZReplayRequestContext header rows origins (unary (7^v))
          (wireList (List.ofFn (flatTrapPermutation run.π))) (tup (List.ofFn fun g => [order g]))
        let complete := tup [header,rows,origins,wireList (List.ofFn operand),tup live]
        current past i.val = some (tup live) →
        prepare (tup [context view,unary i.val,retained view,tup live]) =
          encOpt (some (tup [view,unary i.val,unary (3*7^v),rows,req,complete,unary (clock x)])) →
        (∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r)) →
        ∀ (hLive : ∀ r : Fin 3, (operand r).val < live.length),
        (∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operand r).val]'(hLive r)) →
        (∀ s : Fin 10, (tr[start+s.val]?).map Prod.snd = some (List.ofFn (targetCCZPaddedReplies hCount raw s))) →
        decodeNativeUse split tracks run.π (originalNativeUseAux original) (originalNativeUseKeys original)
          (useBankRawRecord raw) = some decoded →
        let survivorKey := nativeUseBoundaryWorkingKeys split tracks run.π original decoded 10
        let outKeys := LivePreparedRoster.replaceKeys operand old survivorKey
        let outPlace := targetCCZSurvivorPlacement G chosen
        ∀ (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
          (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C)),
        targetCCZLiveUpdate operand (fun r => targetLivePacket (fun j => outPlace (r,j)) (survivorKey r)) live =
          next.rows B.place outKeys →
        let nextState := targetCCZSharedUsePrefix G.place split tracks (fun _ => chosen) raw hCount hGates φ (Fin.last 10)
        TargetPhysicalBoundary B.place resource support run.π (i.val+1) next outKeys nextState →
        current tr (i.val+1) = some (tup (next.rows B.place outKeys)) ∧
        TargetPhysicalBoundary B.place resource support run.π (i.val+1) next outKeys nextState ∧
        ∀ j : Fin 10, current (tr.take (start+j.val)) i.val = some (tup live) := by
  intro x μ v depth ambient gates reports start advance current B run state hPerm hRoster hJobs hDepth hAt
    hOffset hBounds hPast hPrefix hTr chart old resource support R G fallback order keys raw decoded φ view live
    chosen original hCount hGates header rows origins req complete hBefore hRequest hIncoming hLive hData hRaw hDecode
    survivorKey outKeys outPlace next hRows nextState hPhysical
  have hReady : start+10 ≤ tr.length := hTr.ge
  have hStored (j : Fin 10) : ((((tr[start+j.val]?).map Prod.snd).getD []).take (V.msgBound x)) =
      List.ofFn (paddedOutcome (hCount j) ((nativeRawPacketEquiv v _).symm (raw j))) := by
    rw [hRaw j,Option.getD_some]
    exact hCap.takeReport lam C _ (by rw [List.length_ofFn])
  have hUpdate := targetCCZAdvance_honest_onTypedView split tracks hCCZ hCStep R incoming G fallback run.π order
    keys hIncoming V lam C tape tr (clock x) i operand live hLive (context view) (retained view) hGate hData raw decoded
    hCount hGates hReady hRequest hBounds hStored hDecode
  have hSucc : advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i])
      (tup [tup [context view,retained view],unary i.val]) (tup live) = some (tup (next.rows B.place outKeys)) := by
    rw [hGate]
    change targetVerifierOption (cStep (tup [tup [tup [context view,retained view],unary i.val],tup live])) = _
    change _ = some (tup (targetCCZLiveUpdate operand (fun r => targetLivePacket (fun j => outPlace (r,j)) (survivorKey r)) live)) at hUpdate
    rw [hRows] at hUpdate
    exact hUpdate
  have hClip : tr.take start = past := by rw [← hPast]; exact (List.prefix_iff_eq_take.mp hPrefix).symm
  have hTrBlock : tr.length = start+
      (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length := by
    rw [hGate]
    exact hTr
  have hReplay := targetActualTypedReplay_honestStep (retained := retained) hContext hSeed hHadamard hHStep
    hRoots hPrepare split tracks hCCZ hCStep V lam C tape tr i ambient first offsetBits gates reports B run state
    hPerm hRoster hJobs hDepth (fun history h =>
      hAt history (by
        rcases h with he | ⟨k,_,hk,he⟩
        · exact he ▸ hPrefix
        · rw [he,← hClip]; exact List.take_prefix_take_left hk))
    hOffset hBounds hTrBlock (tup live) (tup (next.rows B.place outKeys)) (by rwa [hClip]) hSucc
  refine ⟨hReplay.2,hPhysical,?_⟩
  intro j
  have hj : j.val < (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length := by
    rw [hGate]
    exact j.isLt
  exact hReplay.1 ⟨j.val,hj⟩

end QSampVerif
