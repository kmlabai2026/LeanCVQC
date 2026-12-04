import Theorems.Lem_QSampVerif_ProtocolTargetSelectedActualReplay
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPathCommand
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedTerminalGuard

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 14500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Every strict native target path follows the corresponding physical
selected schedule in the original verifier and returns its literal
sample. Arbitrary unused reply bits stay in the original transcript. -/
theorem targetSelectedGuard_onActualLayout
    {context sendContext bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {hadamard ccz terminal : Str → Str} {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hSeedSpec : TargetInitialFromViewSpec context seed)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hSendH : TargetHadamardSendSpec context bounds hadamard) (hSendZ : TargetTerminalSendSpec context bounds terminal)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (b : TargetPadRefinement lam C) (native : ℕ → RoundStep proverWidth) (msg : ℕ → Str)
    (raw : ∀ k, Qubits (native k).outW.length) (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (output : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let n := Last lam C
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C n ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let Rpath := targetNativePauliPath R.π cap b output native msg raw
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial) →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, (tr.getD (start+j) ([],[])).2.take cap = (List.ofFn (raw j)).take cap) →
      (∀ r : Fin count, ∀ table : Str, let past := tr.take (start+r.val)
        live past (targetCompletedLogicalGates lam C r.val) = some table →
        V.next (V.view x tape past) =
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [V.view x tape past,table])) →
      TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr R.π (replay n) →
      (∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length) →
      (∀ i : TargetCCZIndex lam C,
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = b.order i.val) →
      (∀ i g, targetRefinedCCZMember b i.val g = selected (i,g)) →
      Rpath.passes 0 count (targetOriginalNativeReadPadTapeEquiv hOut R.π split tracks b p).1 →
      V.output view = some (List.ofFn output) ∧
      ∀ r : Fin count, V.next (V.view x tape (tr.take (start+r.val))) = input.command split tracks selected gates reports r.val := by
  intro x μ v depth view start cap count n ctx advance replay live B R hJobs hDepth state initial input keys p Rpath
    hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hDispatch hOutput hFits hOrder hMember hPass
  obtain ⟨hGate,hTerminal⟩ := (targetOriginalNativeReadPadTapeEquiv_literalGuard hOut R.π split tracks cap b output native msg raw hFits p).mp hPass
  obtain ⟨hReplay,hSends⟩ := targetSelectedActualReplay_onStrictTape hContext hSendContext hRoots hPrepare split tracks hHadamard hHStep
    hCCZ hCStep hCmd hSend V lam C tape tr ambient first offsetBits gates reports b native raw selected B R hJobs hDepth state initial
    hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hFits hOrder hMember hGate
  constructor
  · let j := targetReadGateStart lam C n
    have hReply (i : Fin C.outW.length) : let k := Fin.cast (targetTerminalWires_length lam C).symm i
        (tr.getD (start+j+i.val) ([],[])).2.take cap = (List.ofFn (raw (j+i.val))).take cap := by
      intro k
      have hk : j+i.val < count := (List.getElem?_eq_some_iff.mp (targetReadRound_terminal lam C k)).choose
      rw [Nat.add_assoc]
      exact hRaw _ hk
    have hRead (i : Fin C.outW.length) : 3*7^v ≤ ((List.ofFn (raw (j+i.val))).take cap).length := by
      let k := Fin.cast (targetTerminalWires_length lam C).symm i
      have h := targetReadRound_terminal lam C k
      have hk : j+i.val < count := (List.getElem?_eq_some_iff.mp h).choose
      have hf := hFits (j+i.val) hk
      change ((targetReadRounds lam C)[j+i.val]?) = _ at h
      rw [targetReadPadWidth,h,targetRoundPadWidth] at hf
      exact hf
    have hFinal := targetSelectedTerminalOutput_iff hOut R.π split tracks b p input selected B.place V tape start tr (replay n)
      native raw output hOutput (hReplay n le_rfl) hReply hRead
    refine hFinal.mpr (fun i => ?_)
    let s := targetGatePadStateAt R.π split tracks b p n le_rfl
    have hPad : s.remaining.1 = (targetOriginalPadTapeEquiv (targetCompiledGatePadCut R.π split tracks b) 0 n p).1 :=
      targetGatePadStateAt_remaining_live p n le_rfl
    change MeasurementBasis.z.decode v R.π (padComponents _ (s.remaining.1 (targetOutputSelection lam C hOut i))) _ = _
    rw [hPad]
    exact hTerminal i
  · exact targetSelectedPathCommand_of_replay hContext hSeedSpec hRoots hPrepare split tracks hHadamard hHStep hCCZ hCStep hSendH hSendZ hWrap
      V lam C tape tr ambient first offsetBits gates reports b selected B R hJobs hDepth state p
      hPerm hRoster hAt hOffset hBounds hLength hGates hReports hDispatch hReplay hSends

end QSampVerif
