import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestPhysical
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedCut

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection RealCompilerLayout
open NativeEvalProgram NativeProgramEncoding

/-- The strict analytic reports reproduce the complete typed target replay
when read from their original offsets in any enclosing transcript. -/
theorem targetCCZReplay_onHonestReports {v base height ambient gates reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates)
    (tr : List (Str × Str)) (start cap : ℕ) :
    let pad (stage : Fin 10) := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    (∀ stage : Fin 10, ((((tr[start+stage.val]?).map Prod.snd).getD []).take cap) = pad stage) →
    let chosen := fun g => xor (useDecodedBit decoded.2.2 g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks chosen keys
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
      (useBankRawRecord raw) = some decoded →
    ∃ states : Fin 11 → NativeCCZKeyState v,
      (∀ j : Fin 11,
        (List.range j.val).foldl (fun s r => s.bind (targetCCZNativeAdvance G fallback split tracks π order r
          ((((tr[start+r]?).map Prod.snd).getD []).take cap)))
          (some (targetCCZInitialKeyState G.incomingPlace keys)) = some (states j)) ∧
      let final := states (Fin.last 10)
      let actual := final.verifierState.member 0 0
      actual = chosen ∧
      final.live (targetCCZSurvivorPlacement G actual) (fun r => targetCCZUseKeyOrigin R fallback actual
        (targetCCZSurvivorChoice r)) = nativeUseBoundaryWorkingKeys split tracks π original decoded 10 := by
  intro pad hRaw chosen original hDecode
  obtain ⟨states,hAt,hMember,hKeys,_⟩ := targetCCZHonestReplay_runOnBank G fallback split tracks π order keys
    raw hCount hGates decoded hDecode
  let seed := targetCCZInitialKeyState G.incomingPlace keys
  let p (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
  let actual (j : ℕ) := ((((tr[start+j]?).map Prod.snd).getD []).take cap)
  let advance (reports : ℕ → Str) (state : Option (NativeCCZKeyState v)) (j : ℕ) :=
    state.bind (targetCCZNativeAdvance G fallback split tracks π order j (reports j))
  have hPaired (js : List ℕ) (hjs : ∀ j ∈ js,j < 10) (s : Option (NativeCCZKeyState v)) :
      js.foldl (advance actual) s = js.foldl (advance p) s := by
    induction js generalizing s with
    | nil => rfl
    | cons j js ih =>
      have hj := hjs j List.mem_cons_self
      have he : actual j = p j := by simpa only [p,dif_pos hj] using hRaw ⟨j,hj⟩
      rw [List.foldl_cons,List.foldl_cons,ih (fun k hk => hjs k (List.mem_cons_of_mem _ hk))]
      exact congrArg (List.foldl (advance p) · js) (congrArg (fun raw => s.bind
        (targetCCZNativeAdvance G fallback split tracks π order j raw)) he)
  refine ⟨states,?_,hMember,hKeys⟩
  intro j
  exact (hPaired _ (fun k hk => (List.mem_range.mp hk).trans_le (Nat.lt_succ_iff.mp j.isLt)) (some seed)).trans (hAt j)

/-- The literal target gate callback accepts a strict honest physical
record at its actual transcript offsets, and installs the three original
survivor records with the analytically updated private keys. -/
theorem targetCCZAdvance_honest_onTypedView {prepare finish bounds step : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFinish : TargetCCZTranscriptAdvanceSpec split tracks finish)
    (hStep : TargetCCZAdvanceFromViewSpec prepare finish bounds step)
    {v base height ambient gates reports : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6) (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (live : List Str) (hLive : ∀ r, (operands r).val < live.length) (ctx retained : Str)
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2))
    (hData : ∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operands r).val]'(hLive r))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates) :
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
    let pad (stage : Fin 10) := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    (∀ stage : Fin 10, ((((tr[start+stage.val]?).map Prod.snd).getD []).take (V.msgBound x)) = pad stage) →
    let chosen := fun g => xor (useDecodedBit decoded.2.2 g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks chosen keys
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
        (useBankRawRecord raw) = some decoded →
    let finalKeys := nativeUseBoundaryWorkingKeys split tracks π original decoded 10
    let place := targetCCZSurvivorPlacement G chosen
    let result := tup (targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (finalKeys r)) live)
    targetVerifierOption (step (tup [tup [tup [ctx,retained],unary i.val],tup live])) = some result := by
  intro x start hFit header rows origins replay complete view hPrepare hBounds pad hRaw chosen original hDecode finalKeys place result
  obtain ⟨states,hAt,hMember,hKeys⟩ := targetCCZReplay_onHonestReports G fallback split tracks π order keys raw decoded
    hCount hGates tr start (V.msgBound x) hRaw hDecode
  let seed := targetCCZInitialKeyState G.incomingPlace keys
  let actual (j : ℕ) := ((((tr[start+j]?).map Prod.snd).getD []).take (V.msgBound x))
  let advance (state : Option (NativeCCZKeyState v)) (j : ℕ) :=
    state.bind (targetCCZNativeAdvance G fallback split tracks π order j (actual j))
  have hFinal : (List.range 10).foldl advance (some seed) = some (states (Fin.last 10)) := hAt (Fin.last 10)
  have hRun := targetCCZAdvance_onTypedView split tracks hFinish hStep R incoming G fallback π order keys hIncoming
    V lam C tape tr prefixStart gates reports i operands live hLive ctx retained hGate hData hFit hPrepare hBounds
  let emit (s : NativeCCZKeyState v) :=
    let member := s.verifierState.member 0 0
    let atWire := targetCCZSurvivorPlacement G member
    let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
    tup (targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => atWire (r,j)) (s.live atWire origin r)) live)
  change step _ = encOpt (((List.range 10).foldl advance (some seed)).map emit) at hRun
  rw [hRun,hFinal,Option.map_some,targetVerifierOption_encOpt]
  apply congrArg some
  apply congrArg tup
  refine congrArg (fun rec => targetCCZLiveUpdate operands rec live) ?_
  funext r
  dsimp only [emit,result,place]
  exact congrArg₂ targetLivePacket
    (congrArg (fun member j => targetCCZSurvivorPlacement G member (r,j)) hMember)
    (congrFun hKeys r)

/-- The actual target sender computes each of the ten physical commands
on an enclosing strict honest record from its own earlier clipped replies.
The packet chart is the same one used by the grouped ordered action. -/
theorem targetCCZSend_honest_onTypedView {context prepare command bounds send : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec context prepare command bounds send)
    {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6) (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (stage : Fin 10) (live retained complete : Str)
    (hGateWidth : 16*(3*7^v) ≤ gates) (hReplyWidth : 16*(3*7^v) ≤ reports)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord) :
    let x := commonInput lam C
    let start := prefixStart+targetReadGateStart lam C i.val
    let cut := start+stage.val
    start+10 ≤ tr.length →
    let rows := tup (List.ofFn incoming)
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let replay := targetCCZReplayRequestContext header rows (tup (List.ofFn fun g => (fallback g).code))
      (unary (7^v)) (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    let view := V.view x tape (tr.take cut)
    prepare (tup [context view,unary i.val,retained,live]) =
      encOpt (some (tup [view,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    let hCount := fun s => ((Nat.mul_le_mul_right (3*7^v) (cczUseReadWord_bound s)).trans hReplyWidth)
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    (∀ s : Fin 10, ((((tr[start+s.val]?).map Prod.snd).getD []).take (V.msgBound x)) = pad s) →
    let chosen := fun g => xor (useDecodedBit decoded.2.2 g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks chosen keys
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
      (useBankRawRecord raw) = some decoded →
    let place := targetCCZReadPlacement split tracks chosen stage G.place
    let E := packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage) place
    send (tup [TargetReadRound.callbackInput (.ccz i.val stage) (tup [view,live]),retained]) =
      evalProgram ambient gates reports E le_rfl := by
  intro x start cut hFit rows header replay view hPrepare hBounds hCount pad hRaw chosen original hDecode place E
  let hGates := fun s => ((Nat.mul_le_mul_right (3*7^v) (cczUseReadGateWord_bound s)).trans hGateWidth)
  obtain ⟨states,hAt,hMember,_⟩ := targetCCZReplay_onHonestReports G fallback split tracks π order keys raw decoded
    hCount hGates tr start (V.msgBound x) hRaw hDecode
  let advance := targetCCZNativeAdvance G fallback split tracks π order
  let actual (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
  let seed := some (targetCCZInitialKeyState G.incomingPlace keys)
  let past := tr.take cut
  let pastReply (r : ℕ) := ((((past[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
  have hPast := (targetNativeReplay_take advance seed start stage.val (V.msgBound x) cut tr le_rfl).trans
    (hAt stage.castSucc)
  have hCountPast : min (past.length-start) stage.val = stage.val := by
    change min ((tr.take cut).length-start) stage.val = stage.val
    rw [List.length_take,Nat.min_eq_left (show cut ≤ tr.length by dsimp only [cut]; have := stage.isLt; omega)]
    change min (start+stage.val-start) stage.val = stage.val
    rw [Nat.add_sub_cancel_left,Nat.min_self]
  have hPlace : targetCCZReadPlacement split tracks ((states stage.castSucc).verifierState.member 0 0) stage G.place = place := by
    apply targetCCZReadPlacement_agrees
    intro g hg
    exact (targetCCZNativeCompleted_member_agrees G fallback split tracks π order (targetCCZInitialKeyState G.incomingPlace keys)
      actual stage.val 10 g hg stage.isLt.le _ _ (hAt stage.castSucc) (hAt (Fin.last 10))).trans (congrFun hMember g)
  have hNative := hCommand R incoming G fallback π order keys hIncoming V lam C tape past prefixStart gates reports
    i stage hGateWidth hReplyWidth
  change command (tup [view,unary i.val,unary stage.val,unary ambient,unary gates,unary reports,unary (3*7^v),rows,replay,unary prefixStart]) =
    (((List.range (min (past.length-start) stage.val)).foldl (fun s r => s.bind (advance r (pastReply r))) seed).map fun st =>
      evalProgram ambient gates reports (packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage)
        (targetCCZReadPlacement split tracks (st.verifierState.member 0 0) stage G.place)) le_rfl).getD [] at hNative
  rw [hCountPast,hPast] at hNative
  let log := tup (past.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hSent := hSend.1 view retained i.val stage.val live (3*7^v) prefixStart ambient gates reports rows replay
    complete x tape log hPrepare rfl hBounds
  refine hSent.trans (hNative.trans ?_)
  simp only [Option.map_some,Option.getD_some]
  rw [hPlace]

end QSampVerif
