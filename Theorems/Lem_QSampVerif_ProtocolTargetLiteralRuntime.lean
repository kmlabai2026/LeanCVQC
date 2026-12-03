import Theorems.Lem_QSampVerif_ProtocolTargetLiteralGateState
import Theorems.Lem_QSampVerif_ProtocolTargetHonestRuntime
import Theorems.Lem_QSampVerif_ProtocolTargetTerminalTranscript
import Theorems.Lem_QSampVerif_ProtocolTargetHonestClock

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection NativeEvalProgram
attribute [local irreducible] protocolScale

/-- The actual bounded verifier view fits on a genuine accepted prefix.
At a target round it dispatches on the certified live chart; on the
complete terminal transcript it decodes the same physical chart. -/
theorem targetLiteralRuntime_at
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal : Str → Str} {clock capacity : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let complete := targetCompletedLogicalGates lam C (tr.length-clock x)
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions := targetLiveCompiledInstructions lam C complete (tup [context view,retained view])
    let current := targetLiteralLive context retained seed hStep cStep V lam C tape tr
    let n := (compiledTargetWord lam C).length
    let beginZ := protocolTargetTerminalStart (clock x) lam C
    let wires := targetTerminalWires lam C
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      R.stateAt split tracks first (V.msgBound x) tr = some state →
      retained view = encOpt (some state.verifierState.code) →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] → clock x ≤ tr.length →
      capacity view = targetLiveTableCapacity logical (3*7^v) ambient →
      ((∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
        (∀ r : Fin (targetReadRounds lam C).length, clock x+r.val = tr.length →
          V.next view = ((current complete).map fun s =>
            TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [view,s])).getD []) ∧
        (∀ (live : List Str) (place : Fin wires.length → Fin (3*7^v) → Fin ambient)
          (key : Fin wires.length → Pad (Positions v)) (hLive : ∀ i : Fin wires.length, wires[i].val < live.length)
          (hRounds : beginZ+wires.length ≤ tr.length),
          current complete = some (tup live) →
          (∀ i : Fin wires.length, live[wires[i].val]'(hLive i) = targetLivePacket (place i) (key i)) →
          let raw (i : Fin wires.length) := (tr[beginZ+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x)
          V.output view = targetTerminalOutput (List.ofFn fun i => if 3*7^v ≤ (raw i).length then
            MeasurementBasis.z.decode v R.π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
            else none))) →
      (∀ table, current complete = some table → ∀ r : Fin (targetReadRounds lam C).length, clock x+r.val = tr.length →
        V.next view = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [view,table])) ∧
      ∀ (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C n) (protocolPreparationJobs lam C))
        (keys : RegisterKeys v logical) (hLen : tr.length = beginZ+wires.length),
        current n = some (tup (chart.rows B.place keys)) →
        V.output view = targetTerminalOutput (List.ofFn fun j : Fin wires.length =>
          let word := (tr[beginZ+j.val]'(by have := j.isLt; omega)).2.take (V.msgBound x)
          if 3*7^v ≤ word.length then MeasurementBasis.z.decode v R.π (keys wires[j])
            (nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0) else none) := by
  intro x μ v depth view logical complete advance instructions current n beginZ wires B R state
    hPerm hRoster hJobs hDepth hState hRetained hBank hOffset hBounds hClock hCap hRuntime
  have hFit := (targetActualTypedReplay_layout (retained := retained) hContext hSeed hHadamard hHStep
    hRoots hPrepare split tracks hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports B R state
    hPerm hRoster hJobs hDepth hState hRetained hBank hOffset hBounds hClock).2.1
  obtain ⟨hDispatch,hOutput⟩ := hRuntime (fun pre hPre => hCap.symm ▸ hFit pre hPre)
  refine ⟨?_,?_⟩
  · intro table hTable r hLen
    rw [hDispatch r hLen,hTable,Option.map_some,Option.getD_some]
  · intro chart keys hLen hNow
    have hComplete : complete = n := by
      apply targetCompletedLogicalGates_terminal
      change targetReadGateStart lam C n ≤ tr.length-clock x
      change tr.length = clock x+targetReadGateStart lam C n+wires.length at hLen
      omega
    let live := chart.rows B.place keys
    let place (j : Fin wires.length) (b : Fin (3*7^v)) := B.place (chart.place (wires[j],b))
    let key (j : Fin wires.length) := keys wires[j]
    have hLive (j : Fin wires.length) : wires[j].val < live.length := by
      simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using wires[j].isLt
    have hRows (j : Fin wires.length) : live[wires[j].val]'(hLive j) = targetLivePacket (place j) (key j) :=
      targetLiveRecords_at _ _ _
    exact hOutput live place key hLive hLen.ge (hComplete.symm ▸ hNow) hRows

end QSampVerif
