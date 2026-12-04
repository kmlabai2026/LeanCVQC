import Theorems.Lem_QSampVerif_ProtocolTargetSelectedLiveChart

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeEvalProgram NativeProgramEncoding
attribute [local irreducible] protocolScale

private theorem selectedEvalProgram_congr {ambient gates reports : ℕ} {E F : EvalCircuit}
    (h : E = F) (hE : E.N ≤ ambient) (hF : F.N ≤ ambient) :
    evalProgram ambient gates reports E hE = evalProgram ambient gates reports F hF := by
  subst F
  rfl

/-- The actual Hadamard sender uses the corresponding common physical
schedule command once its original carried live chart is identified. -/
theorem targetHadamardSend_onSelectedSchedule {context bank bounds send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetHadamardSendSpec context bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (ambient gates reports : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let view := V.view x tape tr
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
      (pads : RegisterKeys v logical),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      bank view = tup [wireList (List.ofFn B.perm),tup B.roster] →
      bounds x = tup [unary ambient,unary gates,unary reports] →
      2*(3*7^v) ≤ gates → 2*(3*7^v) ≤ reports →
      (∀ r j, B.place (chart.place (r,j)) = input.liveAt selected i.val (r,j)) →
      send (TargetReadRound.callbackInput (.hadamard i.val) (tup [view,tup (chart.rows B.place pads)])) =
        input.command split tracks selected gates reports (targetReadGateStart lam C i.val) := by
  intro x μ v depth logical view B R hJobs hDepth state chart pads input hBank hBounds hGateWidth hReplyWidth hChart
  obtain ⟨cmd,_,hSendAt,_,hCircuit⟩ := targetHadamardCommand_fromLayout hContext hSend V lam C tape tr ambient gates reports
    i q hGate B chart pads hBank hBounds hGateWidth hReplyWidth
  let place := (targetHadamardLiveAddress i q hGate chart).trans B.place
  have hOld (j : Fin (3*7^v)) : place (0,j) = input.liveAt selected i.val (q,j) := by
    change B.place (targetHadamardLiveAddress i q hGate chart (0,j)) = _
    rw [targetHadamardLiveAddress_data]
    exact hChart q j
  have hFirst (j : Fin (3*7^v)) : place (1,j) = input.hadamard ⟨i,by rw [hGate]; rfl⟩ (0,j) := by
    change B.place (targetHadamardLiveAddress i q hGate chart (1,j)) = _
    rw [targetHadamardLiveAddress_resource]
    have h := B.selectedPhysicalInput_hadamard R hJobs hDepth state i q hGate
    exact (congrFun h (0,j)).symm
  refine hSendAt.trans ?_
  rw [input.command_hadamard split tracks selected gates reports i q hGate place hOld hFirst]
  exact selectedEvalProgram_congr hCircuit cmd.dataFits le_rfl

/-- The actual terminal sender uses the corresponding original output
packet of the final common physical chart. -/
theorem targetTerminalSend_onSelectedSchedule {context bank bounds send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSend : TargetTerminalSendSpec context bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (ambient gates reports : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (i : Fin (targetTerminalWires lam C).length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let n := (compiledTargetWord lam C).length
    let view := V.view x tape tr
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C n) (protocolPreparationJobs lam C))
      (pads : RegisterKeys v logical),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      bank view = tup [wireList (List.ofFn B.perm),tup B.roster] →
      bounds x = tup [unary ambient,unary gates,unary reports] → 3*7^v ≤ reports →
      (∀ r j, B.place (chart.place (r,j)) = input.liveAt selected n (r,j)) →
      send (TargetReadRound.callbackInput (.terminalZ i.val) (tup [view,tup (chart.rows B.place pads)])) =
        input.command split tracks selected gates reports (targetReadGateStart lam C n+i.val) := by
  intro x μ v depth logical n view B R hJobs hDepth state chart pads input hBank hBounds hReplyWidth hChart
  obtain ⟨cmd,_,hSendAt,_,hCircuit⟩ := targetTerminalCommand_fromLayout hContext hSend V lam C tape tr ambient gates reports
    (targetInstructionRosterBase lam C n) i B chart pads hBank hBounds hReplyWidth
  let place := targetTerminalLivePlacement i chart B.place
  have hPlace (j : Fin (3*7^v)) : place (0,j) = input.liveAt selected n ((targetTerminalWires lam C)[i],j) :=
    hChart ((targetTerminalWires lam C)[i]) j
  refine hSendAt.trans ?_
  rw [input.command_terminal split tracks selected gates reports i place hPlace]
  exact selectedEvalProgram_congr hCircuit cmd.dataFits le_rfl

end QSampVerif
