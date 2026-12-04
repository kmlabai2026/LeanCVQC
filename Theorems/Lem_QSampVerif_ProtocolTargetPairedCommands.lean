import Theorems.Lem_QSampVerif_ProtocolTargetHadamardFromRoster
import Theorems.Lem_QSampVerif_ProtocolTargetCCZViewRuntime
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalCommands
import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetPairedFeedback

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
attribute [local irreducible] protocolScale

/-- The original H commands agree across private pad choices when their
physical live chart and prepared resource roster agree. -/
theorem targetHadamardCommand_eq_of_layout_keys {context bank bounds send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetHadamardSendSpec context bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str))
    (ambient gates reports : ℕ) (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
      (padsL padsR : Fin logical → Pad (Positions v)),
      bank viewL = tup [wireList (List.ofFn B.perm),tup B.roster] → bank viewR = tup [wireList (List.ofFn B.perm),tup B.roster] →
      bounds x = tup [unary ambient,unary gates,unary reports] →
      2*(3*7^v) ≤ gates → 2*(3*7^v) ≤ reports →
      send (TargetReadRound.callbackInput (.hadamard i.val) (tup [viewL,tup (chart.rows B.place padsL)])) =
        send (TargetReadRound.callbackInput (.hadamard i.val) (tup [viewR,tup (chart.rows B.place padsR)])) := by
  intro x μ v depth logical viewL viewR B chart padsL padsR hBankL hBankR hBounds hGates hReports
  obtain ⟨L,hLeaf,hFit,hWidths,hRoster,hWire⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
    lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
  let place := (targetHadamardLiveAddress i q hGate chart).trans B.place
  have hResource (j : Fin (3*7^v)) : preparationLeafPacket L ⟨0,hLeaf⟩ ⟨0,by decide⟩ j = place (1,j) :=
    hWire ⟨0,by decide⟩ j
  have hModel (tape : Str) (tr : List (Str × Str)) (pads : Fin logical → Pad (Positions v))
      (hb : bank (V.view x tape tr) = tup [wireList (List.ofFn B.perm),tup B.roster]) :=
    let live := chart.rows B.place pads
    have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
    have hData : live[q.val]'hLive = targetLivePacket (fun j => place (0,j)) (pads q) := targetLiveRecords_at _ _ _
    hSend V lam C tape tr i q place (pads q) L B.keys B.roster live depth (clock x) gates reports
      (wireList (List.ofFn B.perm)) hLeaf hLive hGate hData hResource hFit hWidths B.keyDigits hRoster hGates hReports
      (hContext V lam C tape tr _ _ hb) hBounds
  exact (hModel leftTape left padsL hBankL).trans (hModel rightTape right padsR hBankR).symm

/-- Under the same typed live H packet and accepted resource roster,
the two original verifier callbacks emit the exact same circuit word. -/
theorem targetHadamardCommand_eq_of_layout {context bank bounds send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetHadamardSendSpec context bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str))
    (ambient gates reports : ℕ) (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
      (pads : Fin logical → Pad (Positions v)),
      bank viewL = tup [wireList (List.ofFn B.perm),tup B.roster] → bank viewR = tup [wireList (List.ofFn B.perm),tup B.roster] →
      bounds x = tup [unary ambient,unary gates,unary reports] →
      2*(3*7^v) ≤ gates → 2*(3*7^v) ≤ reports →
      let live := chart.rows B.place pads
      send (TargetReadRound.callbackInput (.hadamard i.val) (tup [viewL,tup live])) =
        send (TargetReadRound.callbackInput (.hadamard i.val) (tup [viewR,tup live])) := by
  intro x μ v depth logical viewL viewR B chart pads hBankL hBankR hBounds hGates hReports live
  exact targetHadamardCommand_eq_of_layout_keys hContext hSend V lam C leftTape rightTape left right
    ambient gates reports i q hGate B chart pads pads hBankL hBankR hBounds hGates hReports

/-- The original terminal Z command depends on its final physical wire
placement, while the consuming decoder may use different private pads. -/
theorem targetTerminalCommand_eq_of_layout_keys {context bank bounds send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetTerminalSendSpec context bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str))
    (ambient gates reports cut : ℕ) (i : Fin (targetTerminalWires lam C).length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (chart : LivePreparedRoster v depth logical cut (protocolPreparationJobs lam C)) (padsL padsR : Fin logical → Pad (Positions v)),
      bank viewL = tup [wireList (List.ofFn B.perm),tup B.roster] → bank viewR = tup [wireList (List.ofFn B.perm),tup B.roster] →
      bounds x = tup [unary ambient,unary gates,unary reports] → 3*7^v ≤ reports →
      send (TargetReadRound.callbackInput (.terminalZ i.val) (tup [viewL,tup (chart.rows B.place padsL)])) =
        send (TargetReadRound.callbackInput (.terminalZ i.val) (tup [viewR,tup (chart.rows B.place padsR)])) := by
  intro x μ v depth logical viewL viewR B chart padsL padsR hBankL hBankR hBounds hReports
  let q := (targetTerminalWires lam C)[i]
  let place := targetTerminalLivePlacement i chart B.place
  have hModel (tape : Str) (tr : List (Str × Str)) (pads : Fin logical → Pad (Positions v))
      (hb : bank (V.view x tape tr) = tup [wireList (List.ofFn B.perm),tup B.roster]) :=
    let live := chart.rows B.place pads
    have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
    have hRow := targetTerminalLivePlacement_row i chart B.place pads
    hSend V lam C tape tr i place (pads q) live B.roster depth (clock x) gates reports
      (wireList (List.ofFn B.perm)) hLive hRow hReports (hContext V lam C tape tr _ _ hb) hBounds
  exact (hModel leftTape left padsL hBankL).trans (hModel rightTape right padsR hBankR).symm

/-- The target terminal read command uses the same ordered physical
address whenever the final logical live chart agrees. -/
theorem targetTerminalCommand_eq_of_layout {context bank bounds send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetTerminalSendSpec context bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str))
    (ambient gates reports cut : ℕ) (i : Fin (targetTerminalWires lam C).length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (chart : LivePreparedRoster v depth logical cut (protocolPreparationJobs lam C)) (pads : Fin logical → Pad (Positions v)),
      bank viewL = tup [wireList (List.ofFn B.perm),tup B.roster] → bank viewR = tup [wireList (List.ofFn B.perm),tup B.roster] →
      bounds x = tup [unary ambient,unary gates,unary reports] → 3*7^v ≤ reports →
      let live := chart.rows B.place pads
      send (TargetReadRound.callbackInput (.terminalZ i.val) (tup [viewL,tup live])) =
        send (TargetReadRound.callbackInput (.terminalZ i.val) (tup [viewR,tup live])) := by
  intro x μ v depth logical viewL viewR B chart pads hBankL hBankR hBounds hReports live
  exact targetTerminalCommand_eq_of_layout_keys hContext hSend V lam C leftTape rightTape left right ambient
    gates reports cut i B chart pads pads hBankL hBankR hBounds hReports

/-- If paired views prepare the same rooted attempt and have identical
clipped reports on its completed cuts, the next original CCZ command is
identical, including the reject branch of the partial clock. -/
theorem targetCCZSend_eq_of_reports {context prepare emit bounds send : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hEmit : TargetCCZTranscriptCommandSpec split tracks emit)
    (hSend : TargetCCZSendFromViewSpec context prepare emit bounds send)
    {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6) (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C (leftTape rightTape : Str) (left right : List (Str × Str)) (prefixStart gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (stage : Fin 10)
    (live : List Str) (operandCode retainedL retainedR : Str)
    (hLen : left.length = right.length) (hGates : 16*(3*7^v) ≤ gates) (hReports : 16*(3*7^v) ≤ reports) :
    let x := commonInput lam C
    let start := prefixStart+targetReadGateStart lam C i.val
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let rows := tup (List.ofFn incoming)
    let origins := tup (List.ofFn fun r => (fallback r).code)
    let replay := targetCCZReplayRequestContext header rows origins (unary (7^v))
      (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    let complete := tup [header,rows,origins,operandCode,tup live]
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    prepare (tup [context viewL,unary i.val,retainedL,tup live]) =
      encOpt (some (tup [viewL,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    prepare (tup [context viewR,unary i.val,retainedR,tup live]) =
      encOpt (some (tup [viewR,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    (∀ r < stage.val, (left.getD (start+r) ([],[])).2.take (V.msgBound x) =
      (right.getD (start+r) ([],[])).2.take (V.msgBound x)) →
    send (tup [TargetReadRound.callbackInput (.ccz i.val stage) (tup [viewL,tup live]),retainedL]) =
      send (tup [TargetReadRound.callbackInput (.ccz i.val stage) (tup [viewR,tup live]),retainedR]) := by
  intro x start header rows origins replay complete viewL viewR hL hR hBounds hRaw
  let clipped (tr : List (Str × Str)) := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hSendL := hSend.1 viewL retainedL i.val stage.val (tup live) (3*7^v) prefixStart ambient gates reports
    rows replay complete x leftTape (clipped left) hL rfl hBounds
  have hSendR := hSend.1 viewR retainedR i.val stage.val (tup live) (3*7^v) prefixStart ambient gates reports
    rows replay complete x rightTape (clipped right) hR rfl hBounds
  change send (tup [tup [unary i.val,unary stage.val,tup [viewL,tup live]],retainedL]) =
    send (tup [tup [unary i.val,unary stage.val,tup [viewR,tup live]],retainedR])
  rw [hSendL,hSendR,
    hEmit R incoming G fallback π order keys hIncoming V lam C leftTape left prefixStart gates reports i stage hGates hReports,
    hEmit R incoming G fallback π order keys hIncoming V lam C rightTape right prefixStart gates reports i stage hGates hReports]
  let update := targetCCZNativeAdvance G fallback split tracks π order
  let seed := some (targetCCZInitialKeyState G.incomingPlace keys)
  let read (tr : List (Str × Str)) (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
  let replayState (tr : List (Str × Str)) := (List.range (min (tr.length-start) stage.val)).foldl
    (fun st r => st.bind (update r (read tr r))) seed
  have hAt (tr : List (Str × Str)) (r : ℕ) : read tr r = (tr.getD (start+r) ([],[])).2.take (V.msgBound x) := by
    unfold read
    rw [List.getD_eq_getElem?_getD]
    cases tr[start+r]? <;> rfl
  have hState : replayState left = replayState right := by
    unfold replayState
    rw [hLen]
    have hFold (rs : List ℕ) (s : Option (NativeCCZKeyState v)) (hs : ∀ r ∈ rs, r < stage.val) :
        rs.foldl (fun st r => st.bind (update r (read left r))) s =
          rs.foldl (fun st r => st.bind (update r (read right r))) s := by
      induction rs generalizing s with
      | nil => rfl
      | cons r rs ih =>
        have hOne : read left r = read right r := by rw [hAt,hAt,hRaw r (hs r List.mem_cons_self)]
        rw [List.foldl_cons,List.foldl_cons,hOne]
        exact ih _ (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    exact hFold _ seed (fun r hr => (List.mem_range.mp hr).trans_le (Nat.min_le_right ..))
  let emitState (state : Option (NativeCCZKeyState v)) :=
    (state.map fun st =>
      let place := targetCCZReadPlacement split tracks (st.verifierState.member 0 0) stage G.place
      NativeProgramEncoding.evalProgram ambient gates reports
        (packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage) place) le_rfl).getD []
  exact congrArg emitState hState

end QSampVerif
