import Theorems.Lem_QSampVerif_ProtocolTargetCCZPreparedView
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalCommands

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval NativeEvalProgram RealCompilerLayout TriorthogonalCCZ TrapCode
open NativeProgramEncoding

/-- Every original ten-stage cut of a successful target injection sends
the certified physical read for that cut. The shorter view uses the
same clipped replies and typed incoming masks as the completed gate. -/
theorem targetCCZCommand_onAcceptedCut {f : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks f)
    {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (stage : Fin 10)
    (hGates : 16*(3*7^v) ≤ gates) (hReports : 16*(3*7^v) ≤ reports) :
    let x := commonInput lam C
    let first := prefixStart+targetReadGateStart lam C i.val
    let cut := first+stage.val
    let cap := V.msgBound x
    let seed := some (targetCCZInitialKeyState G.incomingPlace keys)
    let advance := targetCCZNativeAdvance G fallback split tracks π order
    let raw (r : ℕ) := ((((tr[first+r]?).map Prod.snd).getD []).take cap)
    first+10 ≤ tr.length →
    ((List.range 10).foldl (fun s r => s.bind (advance r (raw r))) seed).isSome = true →
    let rows := tup (List.ofFn incoming)
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let context := targetCCZReplayRequestContext header rows (tup (List.ofFn fun g => (fallback g).code))
      (unary (7^v)) (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
      f (tup [V.view x tape (tr.take cut),unary i.val,unary stage.val,unary ambient,unary gates,unary reports,
        unary (3*7^v),rows,context,unary prefixStart]) =
        evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧
      ∃ member : Fin 3 → Bool, cmd.circuit = packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage)
        (targetCCZReadPlacement split tracks member stage G.place) := by
  intro x first cut cap seed advance raw hFit hSuccess rows header context
  let past := tr.take cut
  let rawPast (r : ℕ) := ((((past[first+r]?).map Prod.snd).getD []).take cap)
  let state := (List.range stage.val).foldl (fun s r => s.bind (advance r (rawPast r))) seed
  have hAccepted : state.isSome = true :=
    targetNativeReplay_prefix_accepted advance seed first stage.val 10 cap cut tr stage.isLt.le le_rfl hSuccess
  obtain ⟨st,hst⟩ : ∃ st, state = some st := Option.isSome_iff_exists.mp hAccepted
  let place := targetCCZReadPlacement split tracks (st.verifierState.member 0 0) stage G.place
  let cmd := sharedTargetCCZEval stage place hGates
  have hRead : cmd.circuit.outW.length ≤ reports := by
    rw [sharedTargetCCZEval_circuit]
    exact (packetCliffordEval_sizes (cczUseReadGateWord stage) (cczUseReadWord stage) place).2.le.trans
      ((Nat.mul_le_mul_right _ (cczUseReadWord_bound stage)).trans hReports)
  refine ⟨cmd,hRead,?_,⟨st.verifierState.member 0 0,rfl⟩⟩
  have hAt := hCommand R incoming G fallback π order keys hIncoming V lam C tape past prefixStart gates reports i stage hGates hReports
  let count := min (past.length-first) stage.val
  have hCount : count = stage.val := by
    change min ((tr.take cut).length-first) stage.val = _
    have hPast : (tr.take cut).length = cut := by
      rw [List.length_take,Nat.min_eq_left (by dsimp only [cut]; have := stage.isLt; omega)]
    rw [hPast]
    change min (first+stage.val-first) stage.val = _
    rw [Nat.add_sub_cancel_left,Nat.min_self]
  change f (tup [V.view x tape past,unary i.val,unary stage.val,unary ambient,unary gates,unary reports,
    unary (3*7^v),rows,context,unary prefixStart]) =
    (((List.range count).foldl (fun s r => s.bind (advance r (rawPast r))) seed).map fun st =>
      evalProgram ambient gates reports (packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage)
        (targetCCZReadPlacement split tracks (st.verifierState.member 0 0) stage G.place)) le_rfl).getD [] at hAt
  rw [hCount,show (List.range stage.val).foldl (fun s r => s.bind (advance r (rawPast r))) seed = some st from hst] at hAt
  exact hAt

/-- The literal target view callback sends the same certified native
read after normalization of its accepted rooted request. -/
theorem targetCCZSend_onAcceptedCut {context prepare command bounds send : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec context prepare command bounds send) {v base height ambient : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (incoming : Fin 6 → Str)
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (stage : Fin 10) (live retained complete : Str)
    (hGates : 16*(3*7^v) ≤ gates) (hReports : 16*(3*7^v) ≤ reports) :
    let x := commonInput lam C
    let first := prefixStart+targetReadGateStart lam C i.val
    let cut := first+stage.val
    let cap := V.msgBound x
    let seed := some (targetCCZInitialKeyState G.incomingPlace keys)
    let advance := targetCCZNativeAdvance G fallback split tracks π order
    let raw (r : ℕ) := ((((tr[first+r]?).map Prod.snd).getD []).take cap)
    first+10 ≤ tr.length →
    ((List.range 10).foldl (fun s r => s.bind (advance r (raw r))) seed).isSome = true →
    let rows := tup (List.ofFn incoming)
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let replay := targetCCZReplayRequestContext header rows (tup (List.ofFn fun g => (fallback g).code))
      (unary (7^v)) (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    let view := V.view x tape (tr.take cut)
    prepare (tup [context view,unary i.val,retained,live]) =
      encOpt (some (tup [view,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
      send (tup [TargetReadRound.callbackInput (.ccz i.val stage) (tup [view,live]),retained]) =
        evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧
      ∃ member : Fin 3 → Bool, cmd.circuit = packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage)
        (targetCCZReadPlacement split tracks member stage G.place) := by
  intro x first cut cap seed advance raw hFit hAccept rows header replay view hPrep hBounds
  obtain ⟨cmd,hRead,hNative,hShape⟩ :=
    targetCCZCommand_onAcceptedCut split tracks hCommand R incoming G fallback π order keys hIncoming
      V lam C tape tr prefixStart gates reports i stage hGates hReports hFit hAccept
  let log := tup ((tr.take cut).flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hSent := hSend.1 view retained i.val stage.val live (3*7^v) prefixStart ambient gates reports rows replay complete x tape log
    hPrep rfl hBounds
  exact ⟨cmd,hRead,hSent.trans hNative,hShape⟩

/-- The logical CCZ callback applies the completed typed native
trajectory and atomically installs its three surviving packets. -/
theorem targetCCZAdvance_onTypedView {prepare finish bounds step : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFinish : TargetCCZTranscriptAdvanceSpec split tracks finish)
    (hStep : TargetCCZAdvanceFromViewSpec prepare finish bounds step)
    {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6) (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (live : List Str) (hLive : ∀ r, (operands r).val < live.length) (ctx retained : Str)
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2))
    (hData : ∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operands r).val]'(hLive r)) :
    let x := commonInput lam C
    let start := prefixStart+targetReadGateStart lam C i.val
    start+10 ≤ tr.length →
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let rows := tup (List.ofFn incoming)
    let origins := tup (List.ofFn fun r => (fallback r).code)
    let replay := targetCCZReplayRequestContext header rows origins (unary (7^v))
      (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    let complete := tup [header,rows,origins,wireList (List.ofFn operands),tup live]
    let view := V.view x tape tr
    prepare (tup [ctx,unary i.val,retained,tup live]) =
      encOpt (some (tup [view,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
    let advance := targetCCZNativeAdvance G fallback split tracks π order
    let state := (List.range 10).foldl (fun s r => s.bind (advance r (raw r)))
      (some (targetCCZInitialKeyState G.incomingPlace keys))
    let result (s : NativeCCZKeyState v) :=
      let member := s.verifierState.member 0 0
      let place := targetCCZSurvivorPlacement G member
      let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
      tup (targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origin r)) live)
    step (tup [tup [tup [ctx,retained],unary i.val],tup live]) = encOpt (state.map result) := by
  intro x start hFit header rows origins replay complete view hPrepare hBounds raw advance state result
  let log := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hAt := hStep.1 ctx retained i.val (tup live) view (3*7^v) prefixStart ambient gates reports rows replay complete x tape log
    hPrepare rfl hBounds
  rw [hAt]
  exact hFinish R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart i operands live hLive hGate hData hFit

/-- The completed CCZ update is frozen after its ten original replies.
Extending the transcript cannot change its decoded masks or surviving
physical packet addresses. -/
theorem targetCCZAdvance_take_completed {prepare finish bounds step : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFinish : TargetCCZTranscriptAdvanceSpec split tracks finish)
    (hStep : TargetCCZAdvanceFromViewSpec prepare finish bounds step)
    {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6) (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports cut : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (live : List Str) (hLive : ∀ r, (operands r).val < live.length) (fullContext pastContext fullRetained pastRetained : Str)
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2))
    (hData : ∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operands r).val]'(hLive r)) :
    let x := commonInput lam C
    let start := prefixStart+targetReadGateStart lam C i.val
    start+10 ≤ cut → cut ≤ tr.length →
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let rows := tup (List.ofFn incoming)
    let origins := tup (List.ofFn fun r => (fallback r).code)
    let replay := targetCCZReplayRequestContext header rows origins (unary (7^v))
      (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    let complete := tup [header,rows,origins,wireList (List.ofFn operands),tup live]
    let full := V.view x tape tr
    let past := V.view x tape (tr.take cut)
    prepare (tup [fullContext,unary i.val,fullRetained,tup live]) =
      encOpt (some (tup [full,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    prepare (tup [pastContext,unary i.val,pastRetained,tup live]) =
      encOpt (some (tup [past,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    step (tup [tup [tup [fullContext,fullRetained],unary i.val],tup live]) =
      step (tup [tup [tup [pastContext,pastRetained],unary i.val],tup live]) := by
  intro x start hFit hCut header rows origins replay complete full past hFull hPast hBounds
  have hFullFit : start+10 ≤ tr.length := hFit.trans hCut
  have hPastFit : start+10 ≤ (tr.take cut).length := by
    rw [List.length_take,Nat.min_eq_left hCut]
    exact hFit
  have hFirst := targetCCZAdvance_onTypedView split tracks hFinish hStep R incoming G fallback π order keys hIncoming
    V lam C tape tr prefixStart gates reports i operands live hLive fullContext fullRetained hGate hData hFullFit hFull hBounds
  have hSecond := targetCCZAdvance_onTypedView split tracks hFinish hStep R incoming G fallback π order keys hIncoming
    V lam C tape (tr.take cut) prefixStart gates reports i operands live hLive pastContext pastRetained hGate hData hPastFit hPast hBounds
  let advance := targetCCZNativeAdvance G fallback split tracks π order
  let seed := some (targetCCZInitialKeyState G.incomingPlace keys)
  let raw (tr : List (Str × Str)) (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
  let state (tr : List (Str × Str)) := (List.range 10).foldl (fun s r => s.bind (advance r (raw tr r))) seed
  let result (s : NativeCCZKeyState v) :=
    let member := s.verifierState.member 0 0
    let place := targetCCZSurvivorPlacement G member
    let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
    tup (targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origin r)) live)
  change step _ = encOpt ((state tr).map result) at hFirst
  change step _ = encOpt ((state (tr.take cut)).map result) at hSecond
  rw [hFirst,hSecond,show state (tr.take cut) = state tr from
    targetNativeReplay_take advance seed start 10 (V.msgBound x) cut tr hFit]

end QSampVerif
