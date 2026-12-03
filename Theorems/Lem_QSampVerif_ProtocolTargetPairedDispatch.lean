import Theorems.Lem_QSampVerif_ProtocolTargetPairedCommands
import Theorems.Lem_QSampVerif_ProtocolTargetRootedChart

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- The physical target dispatcher factors through its current typed
live table and the clipped replies received since the target clock. -/
theorem targetDispatch_eq_of_paired_chart
    {context bank retained roots offset prepare bounds hadamard ccz terminal command send sendContext : Str → Str}
    {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardSendSpec context bounds hadamard) (hTerminal : TargetTerminalSendSpec context bounds terminal)
    (hSendCtx : TargetFrontContextSpec clock bank sendContext) (hCmd : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hWrap : ∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
      ccz args = send (tup [args,retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) (r : Fin (targetReadRounds lam C).length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    let completed := targetCompletedLogicalGates lam C r.val
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v)
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C completed) (protocolPreparationJobs lam C))
      (pads : Fin logical → Pad (Positions v)),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      R.stateAt split tracks first (V.msgBound x) left = some s → R.stateAt split tracks first (V.msgBound x) right = some s →
      retained viewL = encOpt (some s.verifierState.code) → retained viewR = encOpt (some s.verifierState.code) →
      bank viewL = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      bank viewR = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      left.length = right.length →
      protocolDistillationOrderTable lam C offsetBits leftTape = protocolDistillationOrderTable lam C offsetBits rightTape →
      (∀ j, clock x ≤ j → (left.getD j ([],[])).2.take (V.msgBound x) = (right.getD j ([],[])).2.take (V.msgBound x)) →
      let live := tup (chart.rows B.place pads)
      TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [viewL,live]) =
        TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [viewR,live]) := by
  intro x μ v depth logical viewL viewR completed B R s chart pads hPerm hRoster hJobs hDepth
    hStateL hStateR hRetainedL hRetainedR hBankL hBankR hOffset hBounds hGates hReports hLen hOrders hRaw live
  have hBankL' : bank viewL = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact hBankL
  have hBankR' : bank viewR = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact hBankR
  have hDesc {d : TargetReadRound} (hd : (targetReadRounds lam C)[r] = d) :
      (targetReadRounds lam C)[r.val]? = some d := List.getElem?_eq_some_iff.mpr ⟨r.isLt,hd⟩
  rcases targetReadRound_cases_at lam C r with ⟨i,q,hGate,_,hd⟩ | ⟨i,a,b,c,stage,hGate,_,hd⟩ | ⟨i,_,hd⟩
  · have hCount : completed = i.val := by
      change targetCompletedLogicalGates lam C r.val = i.val
      unfold targetCompletedLogicalGates
      rw [hDesc hd]
    let hCut := congrArg (targetInstructionRosterBase lam C) hCount
    let typed := chart.transport rfl hCut
    have hRows : live = tup (typed.rows B.place pads) :=
      (congrArg tup (chart.transport_rows rfl hCut B.place B.place (fun _ => rfl) pads)).symm
    have h2Gates : 2*(3*7^v) ≤ gates := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hGates
    have h2Reports : 2*(3*7^v) ≤ reports := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hReports
    rw [hd,hRows]
    exact targetHadamardCommand_eq_of_layout hContext hHadamard V lam C leftTape rightTape left right ambient gates reports
      i q hGate B typed pads hBankL' hBankR' hBounds h2Gates h2Reports
  · have hCount : completed = i.val := by
      change targetCompletedLogicalGates lam C r.val = i.val
      unfold targetCompletedLogicalGates
      rw [hDesc hd]
    let hCut := congrArg (targetInstructionRosterBase lam C) hCount
    let typed := chart.transport rfl hCut
    have hRows : live = tup (typed.rows B.place pads) :=
      (congrArg tup (chart.transport_rows rfl hCut B.place B.place (fun _ => rfl) pads)).symm
    let operands : Fin 3 → Fin logical := ![a,b,c]
    let operand := targetCCZOperandEmbedding lam C i operands hGate
    have hOperand : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2) := hGate
    obtain ⟨rooted,hRootedRows,_⟩ := targetRootedLiveChart i operand hOperand B R hJobs hRoster typed pads
    obtain ⟨A,incoming,G,fallback,initial,hIncoming,_,_,hRequest,_⟩ := targetCCZRootedRequest_geometry hSendCtx hRoots hPrepare
      V lam C leftTape first offsetBits split tracks i operand hOperand R hJobs hDepth s rooted pads hOffset
    have hRequestL := hRequest leftTape rfl left hStateL hBankL
    have hRequestR := hRequest rightTape hOrders.symm right hStateR hBankR
    dsimp only [TargetCCZFixedRequest] at hRequestL hRequestR
    rw [hRootedRows] at hRequestL hRequestR
    let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val)
      (protocolDistillationOrderTable lam C offsetBits leftTape)
    have he := targetCCZSend_eq_of_reports split tracks hCmd hSend A incoming G fallback R.π order initial hIncoming
      V lam C leftTape rightTape left right (clock x) gates reports i stage (typed.rows B.place pads)
      (wireList (List.ofFn operand)) (encOpt (some s.verifierState.code)) (encOpt (some s.verifierState.code))
      hLen hGates hReports hRequestL hRequestR hBounds (fun j _ => hRaw _ (by omega))
    have hWrapL := hWrap i.val stage.val viewL (tup (typed.rows B.place pads))
    have hWrapR := hWrap i.val stage.val viewR (tup (typed.rows B.place pads))
    rw [hd,hRows]
    change ccz (tup [unary i.val,unary stage.val,tup [viewL,tup (typed.rows B.place pads)]]) =
      ccz (tup [unary i.val,unary stage.val,tup [viewR,tup (typed.rows B.place pads)]])
    dsimp only at hWrapL hWrapR
    rw [hRetainedL] at hWrapL
    rw [hRetainedR] at hWrapR
    exact hWrapL.trans (he.trans hWrapR.symm)
  · have hReports' : 3*7^v ≤ reports := (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hReports
    rw [hd]
    exact targetTerminalCommand_eq_of_layout hContext hTerminal V lam C leftTape rightTape left right ambient gates reports
      (targetInstructionRosterBase lam C completed) i B chart pads hBankL' hBankR' hBounds hReports'

end QSampVerif
