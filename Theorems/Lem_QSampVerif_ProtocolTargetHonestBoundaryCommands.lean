import Theorems.Lem_QSampVerif_ProtocolTargetBoundaryFromLayout
import Theorems.Lem_QSampVerif_ProtocolFourDistillationBase

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 10400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode NativeEvalProgram
open NativeProgramEncoding HNTest.NativeMeasurement
attribute [local irreducible] protocolScale

private theorem honestEvalProgram_congr {n g r : ℕ} {E F : EvalCircuit}
    (h : E = F) (hE : E.N ≤ n) (hF : F.N ≤ n) :
    evalProgram n g r E hE = evalProgram n g r F hF := by
  subst F
  rfl

/-- With the current live table present, the original verifier sends the
full gate and readout word for the actual H packet. No later verdict is
needed to justify the command on this boundary. -/
theorem targetHadamardHonestBoundary_next {context bank bounds hadamard ccz terminal : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetHadamardSendSpec context bounds hadamard)
    (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) (hCap : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let view := V.view x tape tr
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
        (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
    bank view = tup [wireList (List.ofFn B.perm),tup B.roster] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    (∀ r : Fin (targetReadRounds lam C).length, r.val = targetReadGateStart lam C i.val →
      V.next view = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
        (tup [view,tup (chart.rows B.place pads)])) →
    (V.next view).take (V.msgBound x) =
      evalProgram ambient gates reports (nativeBellReadEval (pairs := 1)
        ((targetHadamardLiveAddress i q hGate chart).trans B.place)) le_rfl := by
  intro x μ v depth ambient gates reports view B chart pads hBank hBounds hDispatch
  obtain ⟨hGates,hReports⟩ := protocolTargetSlots_fit lam C
  have hg : 2*(3*7^v) ≤ gates := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hGates
  have hr : 2*(3*7^v) ≤ reports := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hReports
  obtain ⟨r,hAt⟩ := List.getElem?_eq_some_iff.mp (targetReadRound_hadamard lam C i q hGate)
  obtain ⟨cmd,_,hSendAt,_,hCircuit⟩ := targetHadamardCommand_fromLayout hContext hSend V lam C tape tr ambient gates reports
    i q hGate B chart pads hBank hBounds hg hr
  let j : Fin (targetReadRounds lam C).length := ⟨targetReadGateStart lam C i.val,r⟩
  have hm := hDispatch j rfl
  change V.next view = TargetReadRound.dispatch hadamard ccz terminal ((targetReadRounds lam C)[j.val]'j.isLt)
    (tup [view,tup (chart.rows B.place pads)]) at hm
  rw [show (targetReadRounds lam C)[j.val]'j.isLt = .hadamard i.val from hAt] at hm
  change V.next view = hadamard (TargetReadRound.callbackInput (.hadamard i.val) (tup [view,tup (chart.rows B.place pads)])) at hm
  have hExact := hm.trans (hSendAt.trans (honestEvalProgram_congr hCircuit cmd.dataFits le_rfl))
  rw [hExact]
  exact hCap.takeProgram lam C _ _

/-- The same interface fixes the terminal Z command on the surviving
authenticated data, including the complete padded reply width. -/
theorem targetTerminalHonestBoundary_next {context bank bounds hadamard ccz terminal : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetTerminalSendSpec context bounds terminal)
    (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) (hCap : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (i : Fin (targetTerminalWires lam C).length) (cut : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let view := V.view x tape tr
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) cut (protocolPreparationJobs lam C))
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
    bank view = tup [wireList (List.ofFn B.perm),tup B.roster] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    (∀ r : Fin (targetReadRounds lam C).length,
      r.val = targetReadGateStart lam C (compiledTargetWord lam C).length+i.val →
      V.next view = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
        (tup [view,tup (chart.rows B.place pads)])) →
    (V.next view).take (V.msgBound x) =
      evalProgram ambient gates reports (nativePacketReadEval .z (targetTerminalLivePlacement i chart B.place)) le_rfl := by
  intro x μ v depth ambient gates reports view B chart pads hBank hBounds hDispatch
  have hReports := (protocolTargetSlots_fit lam C).2
  have hr : 3*7^v ≤ reports := (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hReports
  obtain ⟨r,hAt⟩ := List.getElem?_eq_some_iff.mp (targetReadRound_terminal lam C i)
  obtain ⟨cmd,_,hSendAt,_,hCircuit⟩ := targetTerminalCommand_fromLayout hContext hSend V lam C tape tr ambient gates reports cut
    i B chart pads hBank hBounds hr
  let j : Fin (targetReadRounds lam C).length := ⟨targetReadGateStart lam C (compiledTargetWord lam C).length+i.val,r⟩
  have hm := hDispatch j rfl
  change V.next view = TargetReadRound.dispatch hadamard ccz terminal ((targetReadRounds lam C)[j.val]'j.isLt)
    (tup [view,tup (chart.rows B.place pads)]) at hm
  rw [show (targetReadRounds lam C)[j.val]'j.isLt = .terminalZ i.val from hAt] at hm
  change V.next view = terminal (TargetReadRound.callbackInput (.terminalZ i.val) (tup [view,tup (chart.rows B.place pads)])) at hm
  have hExact := hm.trans (hSendAt.trans (honestEvalProgram_congr hCircuit cmd.dataFits le_rfl))
  rw [hExact]
  exact hCap.takeProgram lam C _ _

end QSampVerif
