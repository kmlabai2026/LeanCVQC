import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutReadout
import Theorems.Lem_QSampVerif_ProtocolTargetHonestActor
import Theorems.Lem_QSampVerif_ProtocolTargetInitializedBank

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

/-- Once the original private target inputs have been recovered from the
accepted Section 10 transcript, the literal verifier and the selected
physical target readout give the same histogram on every signed matrix. -/
theorem protocolNativeLiteralTargetReadout_guardedPaths
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {command send sendContext hadamard ccz terminal : Str → Str} {capacity : Str → ℕ}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSendContext : TargetFrontContextSpec prior.rounds bank sendContext)
    (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    (hSendH : TargetHadamardSendSpec context bounds hadamard) (hSendZ : TargetTerminalSendSpec context bounds terminal)
    (hBounds : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hCapacity : ∀ lam C tape (tr : Transcript) perm roster,
      let view := V.view (commonInput lam C) tape tr
      let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
      bank view = tup [perm,tup roster] →
      capacity view = targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) (Pprep lam C).n)
    (hCallbacks : ProtocolTargetActualCallbacks V prior Pprep context bank retained seed hStep cStep hadamard ccz terminal capacity)
    (hAbsent : ∀ lam C tape (tr : Transcript),
      let x := commonInput lam C
      let view := V.view x tape tr
      let n := targetCompletedLogicalGates lam C (tr.length-prior.rounds x)
      let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
      let instructions := targetLiveCompiledInstructions lam C n (tup [context view,retained view])
      (∀ pre : List (Bool × Str), pre <+: instructions →
        (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
      targetLiteralLive context retained seed hStep cStep V lam C tape tr n = none → V.output view = none)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (past : Transcript)
    (P : Prover) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let output (tr : Transcript) := V.output (V.view x tape tr)
    let width := (compiledTargetCircuit lam C).outW.length
    let e := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
      let place := B.selectedPhysicalInput R hJobs hDepth state
      let pads := B.selectedPadInput R hJobs hDepth state initial
      let order (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
      let selected (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
      let callback (sel : (TargetCCZIndex lam C × Fin 3) → Bool) (tr : Transcript) :=
        (place.command split tracks sel gates reports (tr.length-start)).take cap
      let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
      B.perm = flatTrapPermutation R.π → B.roster = R.roster → past.length = start → offset x = unary (offset x).length →
      (∀ tr, past <+: tr → let view := V.view x tape tr
        (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
        R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
        retained view = encOpt (some state.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)) →
      (nativeAcceptedOutput P next (fun tr => nativeOutputWord width (output tr)) start count past ρ (e z)) =
        if hasWidth then ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count,
          let cb := callback (selected d)
          let b := (d.withOutput z).padRefinement order
          let mask := (targetOriginalNativeReadPadTapeEquiv hOut R.π split tracks b (pads.tape R.π split tracks b)).1
          let K := adaptivePathKraus P cb start count a past
          if (targetNativePauliPath_adaptive R.π cap b z P cb start a past).passes 0 count mask then
            (K * ρ * Kᴴ).trace
          else 0
        else 0 := by
  intro x μ v depth ambient gates reports cap start count next output width e B R hJobs hDepth state initial
    place pads order selected callback hasWidth hPerm hRoster hPast hOffset hView
  let live := targetLiteralLive context retained seed hStep cStep V lam C tape
  let n := (compiledTargetWord lam C).length
  let complete (tr : Transcript) := targetCompletedLogicalGates lam C (tr.length-start)
  let fits (tr : Transcript) :=
    let view := V.view x tape tr
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions := targetLiveCompiledInstructions lam C (complete tr) (tup [context view,retained view])
    ∀ pre : List (Bool × Str), pre <+: instructions →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view
  have hFit (tr : Transcript) (hExt : past <+: tr) : fits tr := by
    obtain ⟨_,hState,hRetained,hBank,_⟩ := hView tr hExt
    have hCap := hCapacity lam C tape tr _ _ hBank
    have hClock : start ≤ tr.length := hPast.symm.trans_le hExt.length_le
    change fits tr
    dsimp only [fits]
    rw [hCap]
    exact (targetActualTypedReplay_layout hContext hSeed hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep
      V lam C tape tr ambient (beforeCCZ.rounds x) (offset x).length gates reports B R state hPerm hRoster.symm
      hJobs hDepth hState hRetained hBank hOffset (hBounds lam C) hClock).2.1
  have hDispatch (tr : Transcript) (hExt : past <+: tr) (r : Fin count) (hLen : start+r.val = tr.length)
      (table : Str) (hTable : live tr (targetCompletedLogicalGates lam C r.val) = some table) :
      V.next (V.view x tape tr) = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
        (tup [V.view x tape tr,table]) := by
    have he : complete tr = targetCompletedLogicalGates lam C r.val := by
      dsimp only [complete]
      rw [← hLen,Nat.add_sub_cancel_left]
    have h := (hCallbacks lam C tape tr (hView tr hExt).1 (hFit tr hExt)).1 r hLen
    change V.next (V.view x tape tr) = ((live tr (complete tr)).map fun s => _).getD [] at h
    rw [he,hTable,Option.map_some,Option.getD_some] at h
    exact h
  have hOutput (tr : Transcript) (hExt : past <+: tr) (hLen : tr.length = start+count) :
      TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr R.π (live tr n) := by
    have hComplete : complete tr = n := by
      dsimp only [complete,n]
      apply targetCompletedLogicalGates_after
      rw [hLen,Nat.add_sub_cancel_left]
    constructor
    · intro hNone
      have hNone' : live tr (complete tr) = none := (congrArg (live tr) hComplete).trans hNone
      exact hAbsent lam C tape tr (hFit tr hExt) hNone'
    · intro rows wires keys hLive hSome hRows
      have hTerm : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length := by
        rw [hLen,show count = (targetReadRounds lam C).length from rfl,targetReadRounds_length_eq]
        change start+targetReadGateStart lam C n+(targetTerminalWires lam C).length ≤ _
        rw [Nat.add_assoc]
      have hSome' : live tr (complete tr) = some (tup rows) := (congrArg (live tr) hComplete).trans hSome
      have h := (hCallbacks lam C tape tr (hView tr hExt).1 (hFit tr hExt)).2 R.roster R.π rows wires keys hLive hTerm
        hSome' (hView tr hExt).2.2.2.1 hRows
      refine h.trans ?_
      unfold targetTerminalDecodeFromTranscript
      congr 1
      apply congrArg List.ofFn
      funext i
      rw [List.getD_eq_getElem _ _ (by have := i.isLt; omega)]
  have hAt (tr : Transcript) (hExt : past <+: tr) := (hView tr hExt).2
  have slots := protocolTargetSlots_fit lam C
  have hGuards := targetActualNativePath_guards hContext hSendContext hSeed hRoots hPrepare split tracks
    hHadamard hHStep hCCZ hCStep hCommand hSend hSendH hSendZ hWrap V lam C hOut tape past ambient
    (beforeCCZ.rounds x) (offset x).length gates reports start P (0 : QState P.n) z B R hJobs hDepth state initial
    hPerm hRoster.symm hPast hAt hOffset (hBounds lam C) slots.1 slots.2 hDispatch hOutput
  exact protocolNativeTargetOutput_guardedPaths hOut R.π split tracks cap order pads P next output callback start past ρ z hGuards

/-- Each retained original preparation path supplies the public chart and
initial target keys for the same continuation used by the signed cuts. -/
theorem protocolNativeWeightedTargetCuts_initializedBank
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str) (start : ℕ) (history : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let frontCount := front.rounds x-start
    let resourceCount := prior.rounds x-front.rounds x
    history.length = start → start ≤ front.rounds x → prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    ∀ (a : Path P start frontCount) (c : Path P (front.rounds x) resourceCount),
      let first := adaptiveResourceHistory P next start frontCount a history
      let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
      (prior.output (prior.view x tape last)).isSome = true →
      last.length = prior.rounds x ∧
      ∃ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
        (_hJobs : R.jobs = protocolPreparationJobs lam C) (_hDepth : 0 < depth) (state : NativeCCZKeyState v)
        (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
        B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length ∧
        R.orders = protocolDistillationOrderTable lam C (offset x).length tape ∧
        (∀ tr, last <+: tr → let view := V.view x tape tr
          (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true ∧
          R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) tr = some state ∧
          retained view = encOpt (some state.verifierState.code) ∧
          bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
          seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)) ∧
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
          (protocolRosterPlansFromTape lam C (offset x).length tape)
        B.MatchesFourData (protocolCoinPrecision μ) (physicalBase x).length
          (2*rspAttemptCount p.calibration p.modes.length p.defect+1)
          (protocolPrivatePermutation lam C (offset x).length tape)
          (protocolPreparationRunTapes lam C (offset x).length tape)
          (protocolCCZRecordedKeys S V lam C (offset x).length tape last p) := by
  intro x μ v depth ambient next frontCount resourceCount hHistory hStart hPrior a c first last hAccepted
  have hFrontTime : front.rounds x ≤ prior.rounds x := by rw [hPrior]; omega
  have hFirst : first.length = front.rounds x := by
    rw [adaptiveResourceHistory_length,hHistory]
    exact Nat.add_sub_of_le hStart
  have hLast : last.length = prior.rounds x := by
    rw [adaptiveResourceHistory_length,hFirst]
    exact Nat.add_sub_of_le hFrontTime
  obtain ⟨B,R,hJobs,hDepth,state,initial,_,_,hPerm,hRoster,hOff,_,_,hAt,_,_,_,_,hOrder,hData⟩ :=
    targetInitializedBank_fromAccepted_original hFront hAuth hLayout hRun hMsg hFrontMsg hContext hSeed
      lam C tape last hPrior hLast hAccepted
  exact ⟨hLast,B,R,hJobs,hDepth,state,initial,hPerm,hRoster,hOff,hOrder,hAt,hData⟩

end QSampVerif.HNTest.NativeMeasurement
