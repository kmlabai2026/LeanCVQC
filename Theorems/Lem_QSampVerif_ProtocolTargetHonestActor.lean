import Theorems.Lem_QSampVerif_ProtocolTargetJointInput
import Theorems.Lem_QSampVerif_ProtocolTargetLiteralContinuation
import Theorems.Lem_QSampVerif_ProtocolTargetLiteralRuntime
import Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical
attribute [local irreducible] protocolScale

/-- Literal callbacks exported by the original target actor on a
passing Section 10 prefix and a bounded live-table trajectory. -/
def ProtocolTargetActualCallbacks (V prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (context bank retained seed hStep cStep hadamard ccz terminal : Str → Str) (capacity : Str → ℕ) : Prop :=
  ∀ lam C tape (tr : Transcript),
    let x := commonInput lam C
    let view := V.view x tape tr
    let start := prior.rounds x
    let complete := targetCompletedLogicalGates lam C (tr.length-start)
    let beginZ := protocolTargetTerminalStart start lam C
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions := targetLiveCompiledInstructions lam C complete (tup [context view,retained view])
    let current := targetLiteralLive context retained seed hStep cStep V lam C tape tr complete
    let wires := targetTerminalWires lam C
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    (prior.output (prior.view x tape (tr.take start))).isSome = true →
    (∀ pre : List (Bool × Str), pre <+: instructions →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
    (∀ r : Fin (targetReadRounds lam C).length, start+r.val = tr.length →
      V.next view = (current.map fun s =>
        TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [view,s])).getD []) ∧
    ∀ (roster : List Str) (π : Equiv.Perm (Positions v)) (live : List Str)
      (place : Fin wires.length → Fin (3*7^v) → Fin (Pprep lam C).n)
      (key : Fin wires.length → Pad (Positions v))
      (hLive : ∀ i : Fin wires.length, wires[i].val < live.length)
      (hRounds : beginZ+wires.length ≤ tr.length),
      current = some (tup live) →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation π)),tup roster] →
      (∀ i : Fin wires.length, live[wires[i].val]'(hLive i) = targetLivePacket (place i) (key i)) →
      let raw (i : Fin wires.length) := (tr[beginZ+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x)
      V.output view = targetTerminalOutput (List.ofFn fun i => if 3*7^v ≤ (raw i).length then
        MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
        else none)

/-- Conditional honest target law for the original verifier and shared
interpreter. The accepted bank and all resource locations are supplied
by the original preparation and Section 10 transcripts. -/
def ProtocolTargetHonestContinuationSpec {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (offset bank retained seed : Str → Str) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) : Prop :=
  ∀ lam C tape (base : Transcript),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let rounds := protocolThroughTargetRounds lam C
    let start := protocolThroughCCZRounds lam C
    let P := (Pprep lam C).appendDisclosure
    let ambient := P.n
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M ambient gates reports) rfl rounds
    let work := rounds*((sharedEvalBounds M ambient gates reports).width M.toTM2ComputableAux-ambient)
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    base.length = prior.rounds x →
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let orders (i : Fin (compiledTargetWord lam C).length) :=
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val)
          (protocolDistillationOrderTable lam C (offset x).length tape)
      B.perm = flatTrapPermutation R.π → B.roster = R.roster → offset x = unary (offset x).length →
      (∀ tr, base <+: tr →
        let view := V.view x tape tr
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true ∧
        R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) tr = some state ∧
        retained view = encOpt (some state.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place pads)) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (orders i) (resource i) (support i)) →
      TargetResourceWithin B.place support →
      (∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y) →
      ∀ (φ : QState ambient) (carried : Qubits Q.n),
        let initial : QState Q.n := appendZeroState φ work ∘ xorBits carried
        (∀ j : Fin Q.n, j.val < ambient → carried j = false) →
        TargetInitializedJoint B.place resource support R.π pads φ →
        (∀ j : Fin rounds, start ≤ j.val →
          (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux initial) →
        ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample
          (prior.rounds x) (targetReadRounds lam C).length base initial =
          bornWeight initial * compiledTargetLaw lam C sample

/-- The original bounded verifier callbacks satisfy the conditional
honest Section 11 law on their actual shared native interpreter. -/
theorem protocolTargetHonestContinuation_of_callbacks
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {command send sendContext hadamard ccz terminal : Str → Str} {capacity : Str → ℕ}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSendContext : TargetFrontContextSpec prior.rounds bank sendContext)
    (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    (hSendH : TargetHadamardSendSpec context bounds hadamard)
    (hSendZ : TargetTerminalSendSpec context bounds terminal)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (hCap : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, prior.rounds (commonInput lam C) =
      (Pprep lam C).appendDisclosure.steps.length+protocolThroughCCZRounds lam C)
    (hBounds : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hCapacity : ∀ lam C tape (tr : Transcript) perm roster,
      let view := V.view (commonInput lam C) tape tr
      let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
      bank view = tup [perm,tup roster] →
      capacity view = targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) (Pprep lam C).n)
    (hCallbacks : ProtocolTargetActualCallbacks V prior Pprep context bank retained seed hStep cStep hadamard ccz terminal capacity)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks := by
  intro lam C tape base x μ v depth gates reports rounds start P ambient Q work next answer hBase B R state hJobs hDepth
    pads resource support orders hPerm hRoster hOffset hView hFrozen hWithin hSupport φ carried initial hCore hJoint hFresh sample
  have hAbsolute : base.length = P.steps.length+start := hBase.trans (hClock lam C)
  have hReports : reports ≤ V.msgBound x := (hCap lam C).2.2
  let live := targetLiteralLive context retained seed hStep cStep V lam C tape
  have hAt (tr : Transcript) (h : base <+: tr) :
      R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) tr = some state ∧
      retained (V.view x tape tr) = encOpt (some state.verifierState.code) ∧
      bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] :=
    ⟨(hView tr h).2.1,(hView tr h).2.2.1,(hView tr h).2.2.2.1⟩
  have hRuntime (tr : Transcript) (h : base <+: tr) :=
    targetLiteralRuntime_at (retained := retained) (hadamard := hadamard) (ccz := ccz) (terminal := terminal) hContext hSeed
      hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep V lam C tape tr ambient (beforeCCZ.rounds x)
      (offset x).length gates reports B R state hPerm hRoster.symm hJobs hDepth (hAt tr h).1 (hAt tr h).2.1 (hAt tr h).2.2
      hOffset (hBounds lam C) (hBase ▸ h.length_le) (hCapacity lam C tape tr _ _ (hAt tr h).2.2)
      (fun hCap => by
        obtain ⟨hSend,hOut⟩ := hCallbacks lam C tape tr (hView tr h).1 hCap
        exact ⟨hSend,fun rs pos key hLive hLen hNow hRows => hOut R.roster R.π rs pos key hLive hLen hNow (hAt tr h).2.2 hRows⟩)
  have hInit : TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base 0 base initial :=
    targetLiteralGateState_initial_fromJoint M P gates reports rounds B.place resource support R.π context retained seed hStep cStep
      V tape base pads φ (hView base ⟨[],by simp⟩).2.2.2.2 hJoint carried hCore
  have hLaw := targetLiteralContinuation_compiledLaw hContext hSeed hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep hCommand
    hSendContext hSend hWrap hSendH hSendZ M V Pprep hCap lam C tape base (beforeCCZ.rounds x) (offset x).length
    rounds start hDecoder hBase hAbsolute le_rfl B R state hJobs hDepth hPerm hRoster.symm hAt hOffset (hBounds lam C)
    hReports (fun tr h => (hRuntime tr h).1) (fun tr h => (hRuntime tr h).2) resource support hFrozen hWithin hSupport initial hInit hFresh sample
  rw [hClock lam C]
  exact hLaw

end QSampVerif
