import Theorems.Lem_QSampVerif_ProtocolTargetRootedChart
import Theorems.Lem_QSampVerif_ProtocolTargetCompactRecords

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode NativeEvalProgram
  NativeProgramEncoding
attribute [local irreducible] protocolScale

/-- Each physical cut of a successful logical CCZ uses the same ordered
packets and private controls as that completed gate's authenticated replay. -/
theorem targetCCZCommand_fromLayout {context sendContext bank roots offset prepare feedback bounds step command send : Str → Str}
    {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFeedback : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds step)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)) (stage : Fin 10) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let cut := clock x+targetReadGateStart lam C i.val+stage.val
    let view := V.view x tape (tr.take cut)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v)
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
      (pads : Fin logical → Pad (Positions v)),
      R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ history ∈ [tr,tr.take cut],
        R.stateAt split tracks first (V.msgBound x) history = some s ∧
        bank (V.view x tape history) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      clock x+targetReadGateStart lam C i.val+10 ≤ tr.length →
      let live := chart.rows B.place pads
      let retained := encOpt (some s.verifierState.code)
      ∀ state : Str,
        targetVerifierOption (step (tup [tup [tup [context (V.view x tape tr),retained],unary i.val],tup live])) = some state →
        ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
          send (tup [TargetReadRound.callbackInput (.ccz i.val stage) (tup [view,tup live]),retained]) =
            evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧ SharedEvalCommand.PlacedOn B.activeWires cmd := by
  intro x μ v depth logical cut view B R s chart pads hRoster hJobs hDepth hAt hOffset hBounds hGates hReports hFit live retained state hState
  obtain ⟨hFull,hFullBank⟩ := hAt tr (List.mem_cons_self ..)
  obtain ⟨hPast,hPastBank⟩ := hAt (tr.take cut) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain ⟨rooted,hRows,_⟩ := targetRootedLiveChart i operand hGate B R hJobs hRoster chart pads
  obtain ⟨A,incoming,G,fallback,keys,hIncoming,hRight,hFresh,hRequest,hRange,_⟩ := targetCCZRootedRequest_geometry hContext hRoots hPrepare
    V lam C tape first offsetBits split tracks i operand hGate R hJobs hDepth s rooted pads hOffset
  let hRequest := hRequest tape rfl
  dsimp only [TargetCCZFixedRequest] at hRequest
  have hRequestFull := hRequest tr hFull hFullBank
  have hRequestPast := hRequest (tr.take cut) hPast hPastBank
  rw [hRows] at hRequestFull hRequestPast
  have hLive (r : Fin 3) : (operand r).val < live.length := by
    simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using (operand r).isLt
  have hRight' (r : Fin 3) : incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operand r).val]'(hLive r) := by
    rw [hRight r]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (hLive r)]
    change some _ = (chart.rows B.place pads)[(operand r).val]?
    rw [← hRows]
    symm
    exact List.getElem?_eq_some_iff.mpr ⟨by simp only [LivePreparedRoster.rows,targetLiveRecords_length,Fin.isLt],
      targetLiveRecords_at _ pads (operand r)⟩
  let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C offsetBits tape)
  have hExact := targetCCZAdvance_onTypedView split tracks hFeedback hStep A incoming G fallback R.π order keys hIncoming
    V lam C tape tr (clock x) gates reports i operand live hLive (context (V.view x tape tr)) retained
    hGate hRight' hFit hRequestFull hBounds
  let raw (r : ℕ) := ((((tr[clock x+targetReadGateStart lam C i.val+r]?).map Prod.snd).getD []).take (V.msgBound x))
  let outcome := (List.range 10).foldl (fun o r => o.bind (targetCCZNativeAdvance G fallback split tracks R.π order r (raw r)))
    (some (targetCCZInitialKeyState G.incomingPlace keys))
  change step _ = encOpt (outcome.map _) at hExact
  have hSome := hState
  rw [hExact,targetVerifierOption_encOpt] at hSome
  have hSuccess : outcome.isSome = true := by
    simpa only [Option.isSome_map,Option.isSome_some] using congrArg Option.isSome hSome
  have he : sendContext view = context view := by
    have hL := hSendContext V lam C tape (tr.take cut) _ _ hPastBank
    have hR := hContext V lam C tape (tr.take cut) _ _ hPastBank
    exact hL.trans hR.symm
  obtain ⟨cmd,hReports',hSendAt,member,hCircuit⟩ := targetCCZSend_onAcceptedCut split tracks hCommand hSend A incoming G fallback R.π order keys
    hIncoming V lam C tape tr (clock x) gates reports i stage (tup live) retained _ hGates hReports hFit hSuccess
    (by rw [he]; exact hRequestPast) hBounds
  let k := targetCCZRootOrdinal lam C i.val
  have hk : k < (cczRootJobIndices R.jobs).length := (List.getElem?_eq_some_iff.mp
    (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operand hGate)).choose
  let root := R.rootAt ⟨k,hk⟩
  obtain ⟨small,hs⟩ := targetCCZBank_compact B root.layout (hJobs.symm.trans root.jobsEq)
    (hRoster.symm.trans root.rosterEq.symm) G.place hRange
  refine ⟨cmd,hReports',hSendAt,targetPacketCommand_on (cczUseReadGateWord stage) (cczUseReadWord stage)
    (targetCCZReadPlacement split tracks member stage small) B.activeWires cmd ?_⟩
  rw [hCircuit,← hs]
  rfl

end QSampVerif
