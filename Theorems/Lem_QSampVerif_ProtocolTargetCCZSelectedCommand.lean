import Theorems.Lem_QSampVerif_ProtocolTargetCCZClippedReplay

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation RealCompilerLayout
open NativeEvalProgram NativeProgramEncoding

/-- The original CCZ command on a common physical bank and fixed member
selection. Only the member controls already resolved at this clock
are observable in this command. -/
def targetSelectedCCZCommand {v ambient : ℕ}
    (placement : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selector : Fin 3 → Bool) (stage : Fin 10) (gates reports : ℕ) : Str :=
  let place := targetCCZReadPlacement split tracks selector stage placement
  let E := packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage) place
  evalProgram ambient gates reports E le_rfl

theorem targetSelectedCCZCommand_eq_of_knownMembers {v ambient : ℕ}
    (placement : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : Fin 3 → Bool) (stage : Fin 10) (gates reports : ℕ)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ stage.val → left g = right g) :
    targetSelectedCCZCommand placement split tracks left stage gates reports =
      targetSelectedCCZCommand placement split tracks right stage gates reports := by
  unfold targetSelectedCCZCommand
  rw [targetCCZReadPlacement_agrees placement split tracks left right stage hKnown]

/-- On an original strict transcript, the actual CCZ message agrees
with the common physical command for its known selected members.
The statement allows arbitrary complete prover replies and uses the
verifier's original clipped decoder to establish the selection. -/
theorem targetCCZSend_clipped_onSelectedView {context prepare command bounds send : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec context prepare command bounds send)
    {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6) (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (stage : Fin 10) (live retained complete : Str)
    (hGateWidth : 16*(3*7^v) ≤ gates) (hReplyWidth : 16*(3*7^v) ≤ reports) (decoded : UseDecodedRecord)
    (placement : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (selector : Fin 3 → Bool) (hPlacement : G.place = placement) :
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
    let actual (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
    (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (actual s).length) →
    let chosen := fun g => xor (useDecodedBit decoded.2.2 g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks chosen keys
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
      (useBankRawRecord (targetCCZClippedBankReports v (fun s => actual s))) = some decoded →
    (∀ g, (cczUseControlCut g).val ≤ stage.val → chosen g = selector g) →
    send (tup [TargetReadRound.callbackInput (.ccz i.val stage) (tup [view,live]),retained]) =
      targetSelectedCCZCommand placement split tracks selector stage gates reports := by
  intro x start cut hFit rows header replay view hPrepare hBounds actual hWidth chosen original hDecode hKnown
  have hLiteral := targetCCZSend_clipped_onTypedView split tracks hCommand hSend R incoming G fallback π order keys
    hIncoming V lam C tape tr prefixStart gates reports i stage live retained complete hGateWidth hReplyWidth decoded
    hFit hPrepare hBounds hWidth hDecode
  have hChart :
      targetSelectedCCZCommand G.place split tracks chosen stage gates reports =
        targetSelectedCCZCommand placement split tracks chosen stage gates reports :=
    congrArg (fun place => targetSelectedCCZCommand place split tracks chosen stage gates reports) hPlacement
  exact hLiteral.trans (hChart.trans
    (targetSelectedCCZCommand_eq_of_knownMembers placement split tracks chosen selector stage gates reports hKnown))

end QSampVerif
