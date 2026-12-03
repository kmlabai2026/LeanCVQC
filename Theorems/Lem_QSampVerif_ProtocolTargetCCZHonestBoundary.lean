import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestTranscript
import Theorems.Lem_QSampVerif_ProtocolTargetHonestBoundaryCommands

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 11100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection Distillation NativeEvalProgram NativeProgramEncoding HNTest.NativeMeasurement
attribute [local irreducible] protocolScale

/-- On each strict chronological CCZ report, the original clipped
controller dispatches the exact physical command on the selected bank.
The command depends on the earlier reports at its own cut. -/
theorem targetCCZHonestBoundary_next {context prepare command bounds send hadamard ccz terminal : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec context prepare command bounds send)
    (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) (hCap : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (prefixStart : ℕ)
    (i : Fin (compiledTargetWord lam C).length)
    (stage : Fin 10) (a b c : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a b c)
    (live retained complete : Str) (base height : ℕ) (roster : List Str)
    (incoming : Fin 6 → Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let start := prefixStart+targetReadGateStart lam C i.val
    let cut := start+stage.val
    let view := V.view x tape (tr.take cut)
    start+10 ≤ tr.length →
    ∀ (R : TargetCCZAuxiliaryBank v base height roster) (G : TargetCCZInjectionGeometry R incoming ambient)
      (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
      (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord),
    (∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r)) →
    let rows := tup (List.ofFn incoming)
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let replay := targetCCZReplayRequestContext header rows (tup (List.ofFn fun g => (fallback g).code))
      (unary (7^v)) (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    prepare (tup [context view,unary i.val,retained,live]) =
      encOpt (some (tup [view,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    (∀ (j : Fin 10), ((tr[start+j.val]?).map Prod.snd) = some (List.ofFn (paddedOutcome
      ((Nat.mul_le_mul_right (3*7^v) (cczUseReadWord_bound j)).trans (protocolTargetSlots_fit lam C).2)
      ((nativeRawPacketEquiv v _).symm (raw j))))) →
    let chosen := fun g => xor (useDecodedBit decoded.2.2 g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks chosen keys
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
      (useBankRawRecord raw) = some decoded →
    (∀ r : Fin (targetReadRounds lam C).length, r.val = targetReadGateStart lam C i.val+stage.val →
      V.next view = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [view,live])) →
    ccz (TargetReadRound.callbackInput (.ccz i.val stage) (tup [view,live])) =
      send (tup [TargetReadRound.callbackInput (.ccz i.val stage) (tup [view,live]),retained]) →
    let place := targetCCZReadPlacement split tracks chosen stage G.place
    (V.next view).take (V.msgBound x) = evalProgram ambient gates reports
      (packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage) place) le_rfl := by
  intro x μ v ambient gates reports start cut view hFit R G fallback π order keys raw decoded hIncoming
    rows header replay hPrepare hBounds hRaw chosen original hDecode hDispatch hWrap place
  obtain ⟨hGates,hReports⟩ := protocolTargetSlots_fit lam C
  let hCount (s : Fin 10) := (Nat.mul_le_mul_right (3*7^v) (cczUseReadWord_bound s)).trans hReports
  have hStored (s : Fin 10) :
      (((tr[start+s.val]?).map Prod.snd).getD []).take (V.msgBound x) =
        List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s))) := by
    rw [hRaw s,Option.getD_some]
    exact hCap.takeReport lam C _ (by rw [List.length_ofFn])
  have hAt := targetCCZSend_honest_onTypedView split tracks hCommand hSend R incoming G fallback π order keys hIncoming
    V lam C tape tr prefixStart gates reports i stage live retained complete hGates hReports raw decoded hFit hPrepare hBounds hStored hDecode
  obtain ⟨hr,hDesc⟩ := List.getElem?_eq_some_iff.mp (targetReadRound_ccz lam C i a b c stage hGate)
  let r : Fin (targetReadRounds lam C).length := ⟨targetReadGateStart lam C i.val+stage.val,hr⟩
  have hNext := hDispatch r rfl
  change V.next view = TargetReadRound.dispatch hadamard ccz terminal ((targetReadRounds lam C)[r.val]'r.isLt) (tup [view,live]) at hNext
  rw [show (targetReadRounds lam C)[r.val]'r.isLt = .ccz i.val stage from hDesc] at hNext
  change V.next view = ccz (TargetReadRound.callbackInput (.ccz i.val stage) (tup [view,live])) at hNext
  rw [hNext,hWrap,hAt]
  exact hCap.takeProgram lam C _ _

end QSampVerif
