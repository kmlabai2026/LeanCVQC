import Theorems.Lem_QSampVerif_ProtocolTargetCompactRecords
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardFromRoster
import Theorems.Lem_QSampVerif_ProtocolTargetBoundaryCertification
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalCommands

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode NativeEvalProgram
  NativeProgramEncoding
attribute [local irreducible] protocolScale

/-- The actual H callback reads the authenticated live packet and the first
selected H resource endpoint on disjoint original physical wires. -/
theorem targetHadamardCommand_fromLayout {context bank bounds send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetHadamardSendSpec context bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (ambient gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let view := V.view x tape tr
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
      (pads : Fin logical → Pad (Positions v)),
      bank view = tup [wireList (List.ofFn B.perm),tup B.roster] →
      bounds x = tup [unary ambient,unary gates,unary reports] →
      2*(3*7^v) ≤ gates → 2*(3*7^v) ≤ reports →
      let live := chart.rows B.place pads
      ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
        send (TargetReadRound.callbackInput (.hadamard i.val) (tup [view,tup live])) =
          evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧ SharedEvalCommand.PlacedOn B.activeWires cmd ∧
        cmd.circuit = nativeBellReadEval (pairs := 1) ((targetHadamardLiveAddress i q hGate chart).trans B.place) := by
  intro x μ v depth logical view B chart pads hBank hBounds hGates hReports live
  obtain ⟨L,hLeaf,hFit,hWidths,hRoster,hWire⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
    lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
  let place := (targetHadamardLiveAddress i q hGate chart).trans B.place
  have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
  have hData : live[q.val]'hLive = targetLivePacket (fun j => place (0,j)) (pads q) := targetLiveRecords_at _ _ _
  have hResource (j : Fin (3*7^v)) : preparationLeafPacket L ⟨0,hLeaf⟩ ⟨0,by decide⟩ j = place (1,j) :=
    hWire ⟨0,by decide⟩ j
  have hCtx := hContext V lam C tape tr _ _ hBank
  let cmd := sharedTargetHadamardEval place hGates
  refine ⟨cmd,?_,?_,?_,rfl⟩
  · change (packetCliffordEval (nativeBellReadGateWord 1) (List.finRange 2) place).outW.length ≤ reports
    rw [(packetCliffordEval_sizes _ _ _).2,List.length_finRange]
    exact hReports
  · exact hSend V lam C tape tr i q place (pads q) L B.keys B.roster live depth (clock x) gates reports
      (wireList (List.ofFn B.perm)) hLeaf hLive hGate hData hResource hFit hWidths B.keyDigits hRoster hGates hReports hCtx hBounds
  · apply targetPacketCommand_on (nativeBellReadGateWord 1) (List.finRange 2)
      ((targetHadamardLiveAddress i q hGate chart).trans B.compact.place) B.activeWires cmd
    change nativeBellReadEval (pairs := 1) ((targetHadamardLiveAddress i q hGate chart).trans B.place) = _
    rw [B.place_compact]
    rfl

/-- The terminal callback measures the designated surviving logical wire
using its ordered physical packet on the same retained core. -/
theorem targetTerminalCommand_fromLayout {context bank bounds send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetTerminalSendSpec context bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (ambient gates reports cut : ℕ)
    (i : Fin (targetTerminalWires lam C).length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let view := V.view x tape tr
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (chart : LivePreparedRoster v depth logical cut (protocolPreparationJobs lam C)) (pads : Fin logical → Pad (Positions v)),
      bank view = tup [wireList (List.ofFn B.perm),tup B.roster] →
      bounds x = tup [unary ambient,unary gates,unary reports] → 3*7^v ≤ reports →
      let live := chart.rows B.place pads
      ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
        send (TargetReadRound.callbackInput (.terminalZ i.val) (tup [view,tup live])) =
          evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧ SharedEvalCommand.PlacedOn B.activeWires cmd ∧
        cmd.circuit = nativePacketReadEval .z (targetTerminalLivePlacement i chart B.place) := by
  intro x μ v depth logical view B chart pads hBank hBounds hReports live
  let q := (targetTerminalWires lam C)[i]
  let place := targetTerminalLivePlacement i chart B.place
  have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
  have hRow := targetTerminalLivePlacement_row i chart B.place pads
  let cmd := sharedTargetTerminalEval (g := gates) place
  refine ⟨cmd,?_,?_,?_,rfl⟩
  · change (packetCliffordEval (nativeReadPacketGateWord .z) [0] place).outW.length ≤ reports
    rw [(packetCliffordEval_sizes _ _ _).2,List.length_singleton,Nat.one_mul]
    exact hReports
  · exact hSend V lam C tape tr i place (pads q) live B.roster depth (clock x) gates reports
      (wireList (List.ofFn B.perm)) hLive hRow hReports (hContext V lam C tape tr _ _ hBank) hBounds
  · apply targetPacketCommand_on [] [0] (targetTerminalLivePlacement i chart B.compact.place) B.activeWires cmd
    change nativePacketReadEval .z (targetTerminalLivePlacement i chart B.place) = _
    rw [B.place_compact]
    rfl

end QSampVerif
