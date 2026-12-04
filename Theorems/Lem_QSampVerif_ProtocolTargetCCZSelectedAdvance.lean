import Theorems.Lem_QSampVerif_ProtocolTargetCCZSelectedCommand

set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

/-- The original completed CCZ advance changes exactly the physical
surviving wire records for its actual selected members. This uses the
strict decoder of the complete arbitrary clipped reply, including
all its original key updates. -/
theorem targetCCZAdvance_clipped_onDecoded {prepare finish bounds step : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFinish : TargetCCZTranscriptAdvanceSpec split tracks finish)
    (hStep : TargetCCZAdvanceFromViewSpec prepare finish bounds step)
    {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (live : List Str) (hLive : ∀ r, (operands r).val < live.length) (ctx retained : Str)
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2))
    (hData : ∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operands r).val]'(hLive r))
    (hGateWidth : 16*(3*7^v) ≤ gates) (hReplyWidth : 16*(3*7^v) ≤ reports) (d : UseDecodedRecord) :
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
    let actual (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
    (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (actual s).length) →
    let chosen := fun g => xor (useDecodedBit d.2.2 g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks chosen keys
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
      (useBankRawRecord (targetCCZClippedBankReports v (fun s => actual s))) = some d →
    let place := targetCCZSurvivorPlacement G chosen
    let survivor := nativeUseBoundaryWorkingKeys split tracks π original d 10
    step (tup [tup [tup [ctx,retained],unary i.val],tup live]) =
      encOpt (some (tup (targetCCZLiveUpdate operands (fun r =>
        targetLivePacket (fun j => place (r,j)) (survivor r)) live))) := by
  intro x start hTime header rows origins replay complete view hPrep hBounds actual hWidth chosen original hDecode place survivor
  let hCount (s : Fin 10) := ((Nat.mul_le_mul_right (3*7^v) (cczUseReadWord_bound s)).trans hReplyWidth)
  let hGates (s : Fin 10) := ((Nat.mul_le_mul_right (3*7^v) (cczUseReadGateWord_bound s)).trans hGateWidth)
  let raw := targetCCZClippedBankReports v (fun s => actual s)
  obtain ⟨states,hAt,hMember,hKeys⟩ := targetCCZReplay_onClippedReports G fallback split tracks π order keys raw d
    hCount hGates tr start (V.msgBound x) (fun s => targetCCZClippedBankReports_prefix v reports
      (fun s => actual s) s (hWidth s) (hCount s)) hDecode
  let final := states (Fin.last 10)
  let member := final.verifierState.member 0 0
  let P := targetCCZSurvivorPlacement G member
  let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
  have hReplay := targetCCZAdvance_onTypedView split tracks hFinish hStep R incoming G fallback π order keys
    hIncoming V lam C tape tr prefixStart gates reports i operands live hLive ctx retained hGate hData hTime hPrep hBounds
  have hOutcome :
      (List.range 10).foldl (fun state r =>
        state.bind (targetCCZNativeAdvance G fallback split tracks π order r (actual r)))
        (some (targetCCZInitialKeyState G.incomingPlace keys)) = some final := hAt (Fin.last 10)
  rw [hReplay,hOutcome,Option.map_some]
  change encOpt (some (tup (targetCCZLiveUpdate operands (fun r =>
    targetLivePacket (fun j => P (r,j)) (final.live P origin r)) live))) = _
  rw [show final.live P origin = survivor from hKeys]
  rw [show P = place from congrArg (targetCCZSurvivorPlacement G) hMember]

end QSampVerif
