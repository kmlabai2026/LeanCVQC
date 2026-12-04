import Theorems.Lem_QSampVerif_ProtocolTargetCCZDecodedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedCCZKeys
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadInput
import Theorems.Lem_QSampVerif_ProtocolTargetRootedChart

set_option autoImplicit false
set_option maxHeartbeats 4350000
set_option maxRecDepth 13500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- A successful literal target CCZ callback has the full required
clipped widths and a unique complete strict decode on its original
incoming and fresh keys. -/
theorem targetCCZDecode_onSuccessfulLayout
    {context bank roots offset prepare feedback bounds step : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hRoots : TargetCCZRootFromViewSpec roots)
    (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFeedback : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds step)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) (i : TargetCCZIndex lam C)
    (operand : Fin 3 ↪ Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz (operand 0) (operand 1) (operand 2)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let k := clock x+targetReadGateStart lam C i.val.val
    let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape)
    let reply (j : ℕ) := ((((tr[k+j]?).map Prod.snd).getD []).take (V.msgBound x))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
      (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial old : RegisterKeys v (Width lam C))
      (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val.val) (protocolPreparationJobs lam C)),
      let fresh := (B.selectedPadInput run hJobs hDepth state initial).ccz i
      let retained := encOpt (some state.verifierState.code)
      let live := chart.rows B.place old
      run.roster = B.roster →
      run.stateAt split tracks first (V.msgBound x) tr = some state →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation run.π)),tup run.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      k+10 ≤ tr.length → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (targetVerifierOption (step (tup [tup [tup [context view,retained],unary i.val.val],tup live]))).isSome = true →
      (∀ j : Fin 10, (cczUseReadWord j).length*(3*7^v) ≤ (reply j).length) ∧
      ∃! d : UseDecodedRecord,
        let chosen := orderedNativeUseMembers (useDecodedBit d.2.2) order
        let key := targetCCZOriginalUsePads tracks chosen (targetCCZSelectedGateKeys operand old fresh)
        decodeNativeUse split tracks run.π (originalNativeUseAux key) (originalNativeUseKeys key)
          (useBankRawRecord (targetCCZClippedBankReports v (fun s => reply s))) = some d := by
  intro x μ v depth view k order reply B R hJobs hDepth state initial old chart fresh retained live
    hRoster hState hBank hOffset hBounds hTime hGates hReports hSuccess
  obtain ⟨rooted,hRows,_⟩ := targetRootedLiveChart i.val operand hGate B R hJobs hRoster chart old
  obtain ⟨A,incoming,G,fallback,keys,hIncoming,hData,_,hRequest,_,_,_,hMagicKey,hDataKey⟩ :=
    targetCCZRootedRequest_geometry hContext hRoots hPrepare V lam C tape first offsetBits split tracks i.val operand hGate
      R hJobs hDepth state rooted old hOffset
  let r := targetCCZRootOrdinal lam C i.val.val
  let hr := (List.getElem?_eq_some_iff.mp (hJobs.symm ▸ targetCCZRootIndex_at i)).choose
  let root := R.rootAt ⟨r,hr⟩
  let P := root.layout
  let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth root.before root.after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let liveR := rooted.rows global old
  have hLive (q : Fin 3) : (operand q).val < liveR.length := by
    simpa only [liveR,LivePreparedRoster.rows,targetLiveRecords_length] using (operand q).isLt
  have hData' (q : Fin 3) : incoming (E (.inr q)) = liveR[(operand q).val]'(hLive q) :=
    (hData q).trans (targetLiveRecords_at (rooted.place.trans global) old (operand q)).symm
  let hRequests := hRequest tape rfl
  dsimp only [TargetCCZFixedRequest] at hRequests
  have hAdvance := targetCCZAdvance_onTypedView split tracks hFeedback hStep A incoming G fallback R.π order keys hIncoming
    V lam C tape tr (clock x) gates reports i.val operand liveR hLive (context view) retained hGate hData' hTime
    (hRequests tr hState hBank) hBounds
  have hPad := B.selectedPadInput_ccz R hJobs hDepth state initial i
  have hBankKey := targetCCZBankKey_selectedGateKeys G fallback keys operand old fresh
    (fun q => (hMagicKey q).trans (hPad.1 q)) hDataKey (hPad.2 A)
  let seed := targetCCZInitialKeyState G.incomingPlace keys
  let select (d : UseDecodedRecord) := orderedNativeUseMembers (useDecodedBit d.2.2) order
  let raw := targetCCZClippedBankReports v (fun s => reply s)
  let original (member : Fin 3 → Bool) := targetCCZSelectedOriginalPads G fallback tracks member keys
  let opened (member : Fin 3 → Bool) := targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand old fresh)
  have hKeys (member : Fin 3 → Bool) : original member = opened member := by
    change targetCCZOriginalUsePads tracks member (targetCCZBankKey G fallback seed) = _
    rw [hBankKey]
  let decode (member : Fin 3 → Bool) := decodeNativeUse split tracks R.π
    (originalNativeUseAux (original member)) (originalNativeUseKeys (original member)) (useBankRawRecord raw)
  let outcome := (List.range 10).foldl (fun o j => o.bind (targetCCZNativeAdvance G fallback split tracks R.π order j (reply j))) (some seed)
  have hSuccess' : outcome.isSome = true := by
    have hRows' : liveR = live := hRows
    change step (tup [tup [tup [context view,retained],unary i.val.val],tup liveR]) = encOpt (outcome.map _) at hAdvance
    rw [hRows'] at hAdvance
    have hOK := hSuccess
    rw [hAdvance,targetVerifierOption_encOpt,Option.isSome_map] at hOK
    exact hOK
  obtain ⟨final,hFinal⟩ := Option.isSome_iff_exists.mp hSuccess'
  let hWidth (s : Fin 10) := ((Nat.mul_le_mul_right (3*7^v) (cczUseReadWord_bound s)).trans hReports)
  let hCircuit (s : Fin 10) := ((Nat.mul_le_mul_right (3*7^v) (cczUseReadGateWord_bound s)).trans hGates)
  obtain ⟨hFits,d,hDecoded,hMember⟩ := targetCCZReplay_nativeDecode_of_clipped G fallback split tracks R.π order keys reply
    hWidth final hFinal
  have hDecode : decode (select d) = some d := hDecoded
  refine ⟨hFits,d,?_,?_⟩
  · change decodeNativeUse split tracks R.π (originalNativeUseAux (opened (select d)))
      (originalNativeUseKeys (opened (select d))) (useBankRawRecord raw) = some d
    rw [← hKeys]
    exact hDecode
  · intro e hE
    change decodeNativeUse split tracks R.π (originalNativeUseAux (opened (select e)))
      (originalNativeUseKeys (opened (select e))) (useBankRawRecord raw) = some e at hE
    rw [← hKeys] at hE
    have hDecodeE : decode (select e) = some e := hE
    obtain ⟨states,hStates,hMemberE,_⟩ := targetCCZReplay_onClippedReports G fallback split tracks R.π order keys raw e
      hWidth hCircuit tr k (V.msgBound x) (fun s => targetCCZClippedBankReports_prefix v reports (fun s => reply s) s (hFits s) (hWidth s)) hDecodeE
    have hAt : outcome = some (states (Fin.last 10)) := hStates (Fin.last 10)
    have hFinal' : states (Fin.last 10) = final := Option.some.inj (hAt.symm.trans hFinal)
    have hSelect : select e = select d := by
      change (states (Fin.last 10)).verifierState.member 0 0 = select e at hMemberE
      rw [hFinal'] at hMemberE
      exact hMemberE.symm.trans hMember
    rw [hSelect,hDecode] at hDecodeE
    exact (Option.some.inj hDecodeE).symm

end QSampVerif
