import Theorems.Lem_QSampVerif_ProtocolTargetLiteralGateState
import Theorems.Lem_QSampVerif_ProtocolTargetActualTerminal
import Theorems.Lem_QSampVerif_ProtocolTargetHonestBoundaryCommands
import Theorems.Lem_QSampVerif_ProtocolTargetHonestViewClock

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 14000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical
attribute [local irreducible] protocolScale

/-- The final target output uses the same live table on every actual
terminal prefix. Its Z readouts have the compiled Born law on the
original clipped verifier and shared interpreter. -/
theorem targetLiteralTerminal_compiledLaw
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hSend : TargetTerminalSendSpec context bounds terminal)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) (hCap : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (base past : Transcript)
    (first offsetBits rounds startOfTarget : ℕ)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let ambient := P.n
    let n := (compiledTargetWord lam C).length
    let start := startOfTarget+targetReadGateStart lam C n
    let wires := targetTerminalWires lam C
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M ambient gates reports) rfl rounds
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    base.length = clock x → base.length = P.steps.length+startOfTarget →
    start+wires.length ≤ rounds →
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ tr, base <+: tr →
        R.stateAt split tracks first (V.msgBound x) tr = some state ∧
        retained (V.view x tape tr) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      reports ≤ V.msgBound x →
      (∀ tr, base <+: tr → ∀ (j : Fin wires.length) (table : Str), live tr n = some table →
        tr.length = clock x+targetReadGateStart lam C n+j.val →
        ∀ r : Fin (targetReadRounds lam C).length, r.val = targetReadGateStart lam C n+j.val →
          V.next (V.view x tape tr) =
            TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
              (tup [V.view x tape tr,table])) →
      (∀ (tr : Transcript), base <+: tr →
        ∀ (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
          (targetInstructionRosterBase lam C n) (protocolPreparationJobs lam C))
          (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
          (hLen : tr.length = clock x+targetReadGateStart lam C n+wires.length),
        live tr n = some (tup (chart.rows B.place keys)) →
        answer tr = targetTerminalOutput (List.ofFn fun j : Fin wires.length =>
          let word := (tr[clock x+targetReadGateStart lam C n+j.val]'(by have := j.isLt; omega)).2.take (V.msgBound x)
          if 3*7^v ≤ word.length then MeasurementBasis.z.decode v R.π (keys wires[j])
            (nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0) else none)) →
      ∀ (resource : Fin (compiledTargetWord lam C).length → QState ambient)
        (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)) (ψ : QState Q.n),
        TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base n past ψ →
        (∀ j : Fin rounds, start ≤ j.val →
          (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux ψ) →
        ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample
          (P.steps.length+start) wires.length past ψ = bornWeight ψ * compiledTargetLaw lam C sample := by
  intro x μ v depth gates reports P ambient n start wires Q next answer live hBase hAbsolute hFit B R state
    hPerm hRoster hJobs hDepth hAt hOffset hBounds hReports hDispatch hAnswer resource support ψ hReady hClean sample
  obtain ⟨hPrefix,hPast,chart,keys,φ,mask,hLive,hPhysical,hCore,hψ⟩ := hReady
  have hPastAt : past.length = clock x+targetReadGateStart lam C n :=
    hPast.trans (congrArg (·+targetReadGateStart lam C n) hBase)
  have hFixed (tr : Transcript) (hForward : past <+: tr) : live tr n = some (tup (chart.rows B.place keys)) := by
    have h := targetActualTypedReplay_terminalFixed (retained := retained) hContext hSeed
      hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep V lam C tape past tr ambient first offsetBits gates reports
      B R state hPerm hRoster hJobs hDepth (fun tr h => hAt tr (hPrefix.trans h)) hOffset hBounds hPastAt hForward
    exact h.trans hLive
  have hCount : 3*7^v ≤ reports := (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans (protocolTargetSlots_fit lam C).2
  rw [hψ] at hClean ⊢
  apply targetActualTerminal_compiledLaw M P gates reports rounds start V lam C tape past R.π keys chart B.place resource support φ
    hPhysical mask hCore hCount hFit hDecoder hReports hClean
  · intro tr j hForward hLen
    have hPre := hPrefix.trans hForward
    have hBank : bank (V.view x tape tr) = tup [wireList (List.ofFn B.perm),tup B.roster] := by
      rw [hPerm,← hRoster]
      exact (hAt tr hPre).2.2
    exact targetTerminalHonestBoundary_next hContext hSend V Pprep hCap lam C tape tr j _ B chart keys hBank hBounds
      (hDispatch tr hPre j _ (hFixed tr hForward) (hLen.trans (congrArg (·+j.val) hPastAt)))
  · intro tr h hForward hLen
    have hEnd := hLen.trans (congrArg (·+wires.length) hPastAt)
    simpa only [← hPastAt] using hAnswer tr (hPrefix.trans hForward) chart keys hEnd (hFixed tr hForward)

end QSampVerif
