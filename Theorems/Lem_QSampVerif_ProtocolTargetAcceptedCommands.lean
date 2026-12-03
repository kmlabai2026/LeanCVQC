import Theorems.Lem_QSampVerif_ProtocolTargetActualPrefix
import Theorems.Lem_QSampVerif_ProtocolTargetBoundaryFromLayout
import Theorems.Lem_QSampVerif_ProtocolTargetCCZFromLayout

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode NativeEvalProgram
  NativeProgramEncoding
attribute [local irreducible] protocolScale

/-- On a complete accepted target path the literal verifier callback for
any physical cut agrees with the native program selected by the original
preparation records and authenticated live replay. -/
theorem targetCommand_onAcceptedCut_placed
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal command send sendContext : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hHadamardSend : TargetHadamardSendSpec context bounds hadamard) (hTerminalSend : TargetTerminalSendSpec context bounds terminal)
    (hSendCtx : TargetFrontContextSpec clock bank sendContext) (hCmd : TargetCCZTranscriptCommandSpec split tracks command)
    (hCCZSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hWrap : ∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
      ccz args = send (tup [args,retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (cut : ℕ)
    (ambient first offsetBits gates reports : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let full := V.view x tape tr
    let history := tr.take cut
    let view := V.view x tape history
    let total := targetCompletedLogicalGates lam C (tr.length-clock x)
    let earlier := targetCompletedLogicalGates lam C (cut-clock x)
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions (view : Str) (n : ℕ) := targetLiveCompiledInstructions lam C n (tup [context view,retained view])
    let current (view : Str) (n : ℕ) := (instructions view n).foldl (targetLiveAdvance advance) (some (seed view))
    let fit (view : Str) (n : ℕ) := ∀ pre : List (Bool × Str), pre <+: instructions view n →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤
        targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) ambient
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ records ∈ [tr,history],
        R.stateAt split tracks first (V.msgBound x) records = some s ∧
        retained (V.view x tape records) = encOpt (some s.verifierState.code) ∧
        bank (V.view x tape records) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      tr.length = clock x+(targetReadRounds lam C).length → clock x ≤ cut → cut < tr.length →
      (fit full total → (current full total).isSome = true) →
      (fit view earlier → ∀ (r : Fin (targetReadRounds lam C).length), clock x+r.val = cut →
        V.next view = ((current view earlier).map fun state =>
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [view,state])).getD []) →
      ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
        V.next view = evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧ SharedEvalCommand.PlacedOn B.activeWires cmd := by
  intro x μ v depth full history view total earlier advance instructions current fit B R s hPerm hRoster hJobs hDepth hAt
    hOffset hBounds hGates hReports hLen hClock hCut hAccepted hNext
  let rel := cut-clock x
  have hRel : rel < (targetReadRounds lam C).length := by omega
  let r : Fin (targetReadRounds lam C).length := ⟨rel,hRel⟩
  have hRound : clock x+r.val = cut := by change clock x+(cut-clock x) = cut; omega
  have hTotal : total = (compiledTargetWord lam C).length := by
    apply targetCompletedLogicalGates_after
    omega
  have hEarlier : earlier ≤ total := hTotal.symm ▸ targetCompletedLogicalGates_le lam C (cut-clock x)
  let atFull (j : ℕ) := ((instructions full total).take j).foldl (targetLiveAdvance advance) (some (seed full))
  obtain ⟨hState,hRetained,hBank⟩ := hAt tr (by simp)
  obtain ⟨hHistoryState,hHistoryRetained,hHistoryBank⟩ := hAt history (by simp)
  have hHistoryBank' : bank view = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact hHistoryBank
  have hHistoryLen : history.length = cut := by
    change (tr.take cut).length = cut
    rw [List.length_take,Nat.min_eq_left hCut.le]
  obtain ⟨hTyped,hFit,hPresent⟩ := targetActualTypedReplay_layout (retained := retained) hContext hSeed hHadamard hHStep
    hRoots hPrepare split tracks hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports B R s hPerm hRoster hJobs hDepth
    hState hRetained hBank hOffset hBounds (hClock.trans hCut.le)
  obtain ⟨_,hFitHistory,_⟩ := targetActualTypedReplay_layout (retained := retained) hContext hSeed hHadamard hHStep
    hRoots hPrepare split tracks hCCZ hCStep V lam C tape history ambient first offsetBits gates reports B R s hPerm hRoster hJobs hDepth
    hHistoryState hHistoryRetained hHistoryBank hOffset hBounds (by rwa [hHistoryLen])
  have hFullLen : (instructions full total).length = total := by
    simp only [instructions,targetLiveCompiledInstructions,List.length_map,List.length_range]
  have hComplete : (atFull total).isSome = true := by
    change (((instructions full total).take total).foldl (targetLiveAdvance advance) (some (seed full))).isSome = true
    rw [List.take_of_length_le hFullLen.le]
    exact hAccepted hFit
  have hAll (j : ℕ) (hj : j ≤ total) : (atFull j).isSome = true := hPresent hComplete j hj
  have hMatch : current view earlier = atFull earlier :=
    targetActualTypedReplay_take (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep
      V lam C tape tr ambient first offsetBits gates reports cut B R s hPerm hRoster hJobs hDepth hAt hOffset hBounds hClock hCut.le hEarlier
  obtain ⟨state,hLive⟩ := Option.isSome_iff_exists.mp (hAll earlier hEarlier)
  obtain ⟨chart,pads,hChart⟩ := hTyped earlier hEarlier state (by change state ∈ atFull earlier; rw [hLive]; simp)
  have hDispatch := hNext (by simpa only [hHistoryLen] using hFitHistory) r hRound
  change V.next view = ((current view earlier).map fun state =>
    TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [view,state])).getD [] at hDispatch
  rw [hMatch,hLive,Option.map_some,Option.getD_some] at hDispatch
  have hDesc {d : TargetReadRound} (hd : (targetReadRounds lam C)[r] = d) :
      (targetReadRounds lam C)[rel]? = some d := List.getElem?_eq_some_iff.mpr ⟨hRel,hd⟩
  rcases targetReadRound_cases_at lam C r with ⟨i,q,hGate,_,hd⟩ | ⟨i,a,b,c,stage,hGate,hStage,hd⟩ | ⟨i,_,hd⟩
  · have hCount : earlier = i.val := by
      change targetCompletedLogicalGates lam C rel = i.val
      unfold targetCompletedLogicalGates
      rw [hDesc hd]
    let hRosterCut := congrArg (targetInstructionRosterBase lam C) hCount
    let typed := chart.transport rfl hRosterCut
    have hRows := chart.transport_rows rfl hRosterCut B.place B.place (fun _ => rfl) pads
    have hTypedState : state = tup (typed.rows B.place pads) := hChart.trans (congrArg tup hRows).symm
    have h2Gates : 2*(3*7^v) ≤ gates := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hGates
    have h2Reports : 2*(3*7^v) ≤ reports := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hReports
    obtain ⟨cmd,hRead,hCmdAt,hPlace,_⟩ := targetHadamardCommand_fromLayout hContext hHadamardSend V lam C tape history ambient gates reports
      i q hGate B typed pads hHistoryBank' hBounds h2Gates h2Reports
    rw [hd,hTypedState] at hDispatch
    exact ⟨cmd,hRead,hDispatch.trans hCmdAt,hPlace⟩
  · have hCount : earlier = i.val := by
      change targetCompletedLogicalGates lam C rel = i.val
      unfold targetCompletedLogicalGates
      rw [hDesc hd]
    have hNativeCut : clock x+targetReadGateStart lam C i.val+stage.val = cut := by omega
    have hi : i.val < total := by rw [hTotal]; exact i.isLt
    have hFitFull : clock x+targetReadGateStart lam C i.val+10 ≤ tr.length := by
      have hWindow := targetReadWindow_complete lam C (tr.length-clock x) i hi
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hWindow
      omega
    let hRosterCut := congrArg (targetInstructionRosterBase lam C) hCount
    let typed := chart.transport rfl hRosterCut
    have hRows := chart.transport_rows rfl hRosterCut B.place B.place (fun _ => rfl) pads
    have hTypedState : state = tup (typed.rows B.place pads) := hChart.trans (congrArg tup hRows).symm
    have hLiveI : atFull i.val = some state := by rw [← hCount]; exact hLive
    obtain ⟨next,hContinue⟩ := Option.isSome_iff_exists.mp (hAll (i.val+1) (Nat.succ_le_of_lt hi))
    have hStepAt := targetLiveCompiledTrajectory_step_at lam C (tup [context full,retained full]) (seed full)
      (advance := advance) total i hi state next hLiveI hContinue
    rw [hGate,PhysicalEmitter.gateTag,hTypedState] at hStepAt
    let operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)) := ![a,b,c]
    let embedding := targetCCZOperandEmbedding lam C i operands hGate
    have hGate' : (compiledTargetWord lam C)[i] = .ccz (embedding 0) (embedding 1) (embedding 2) := hGate
    have hStep' : targetVerifierOption (cStep (tup [tup [tup [context full,encOpt (some s.verifierState.code)],unary i.val],
        tup (typed.rows B.place pads)])) = some next := by
      change targetVerifierOption (cStep (tup [tup [tup [context full,retained full],unary i.val],tup (typed.rows B.place pads)])) = _ at hStepAt
      rw [hRetained] at hStepAt
      exact hStepAt
    obtain ⟨cmd,hRead,hSendAt,hPlace⟩ := targetCCZCommand_fromLayout hContext hSendCtx hRoots hPrepare split tracks hCCZ hCStep hCmd hCCZSend
      V lam C tape tr ambient first offsetBits gates reports i embedding hGate' stage B R s typed pads hRoster hJobs hDepth
      (by
        rw [hNativeCut]
        intro records h
        exact ⟨(hAt records h).1,(hAt records h).2.2⟩)
      hOffset hBounds hGates hReports hFitFull next hStep'
    rw [hNativeCut] at hSendAt
    rw [hd,hTypedState] at hDispatch
    have hCall := hWrap i.val stage.val view (tup (typed.rows B.place pads))
    dsimp only at hCall
    rw [hHistoryRetained] at hCall
    exact ⟨cmd,hRead,hDispatch.trans (hCall.trans hSendAt),hPlace⟩
  · have hReports' : 3*7^v ≤ reports := (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hReports
    obtain ⟨cmd,hRead,hCmdAt,hPlace,_⟩ := targetTerminalCommand_fromLayout hContext hTerminalSend V lam C tape history ambient gates reports
      (targetInstructionRosterBase lam C earlier) i B chart pads hHistoryBank' hBounds hReports'
    rw [hd,hChart] at hDispatch
    exact ⟨cmd,hRead,hDispatch.trans hCmdAt,hPlace⟩

/-- The full-width view of the same certified physical target command. -/
theorem targetCommand_onAcceptedCut
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal command send sendContext : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hHadamardSend : TargetHadamardSendSpec context bounds hadamard) (hTerminalSend : TargetTerminalSendSpec context bounds terminal)
    (hSendCtx : TargetFrontContextSpec clock bank sendContext) (hCmd : TargetCCZTranscriptCommandSpec split tracks command)
    (hCCZSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hWrap : ∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
      ccz args = send (tup [args,retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (cut : ℕ)
    (ambient first offsetBits gates reports : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let full := V.view x tape tr
    let history := tr.take cut
    let view := V.view x tape history
    let total := targetCompletedLogicalGates lam C (tr.length-clock x)
    let earlier := targetCompletedLogicalGates lam C (cut-clock x)
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions (view : Str) (n : ℕ) := targetLiveCompiledInstructions lam C n (tup [context view,retained view])
    let current (view : Str) (n : ℕ) := (instructions view n).foldl (targetLiveAdvance advance) (some (seed view))
    let fit (view : Str) (n : ℕ) := ∀ pre : List (Bool × Str), pre <+: instructions view n →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤
        targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) ambient
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ records ∈ [tr,history],
        R.stateAt split tracks first (V.msgBound x) records = some s ∧
        retained (V.view x tape records) = encOpt (some s.verifierState.code) ∧
        bank (V.view x tape records) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      tr.length = clock x+(targetReadRounds lam C).length → clock x ≤ cut → cut < tr.length →
      (fit full total → (current full total).isSome = true) →
      (fit view earlier → ∀ (r : Fin (targetReadRounds lam C).length), clock x+r.val = cut →
        V.next view = ((current view earlier).map fun state =>
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [view,state])).getD []) →
      ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
        V.next view = evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  intro x μ v depth full history view total earlier advance instructions current fit B R s hPerm hRoster hJobs hDepth hAt
    hOffset hBounds hGates hReports hLen hClock hCut hAccepted hNext
  obtain ⟨cmd,hRead,hExact,_⟩ := targetCommand_onAcceptedCut_placed hContext hSeed hHadamard hHStep hRoots hPrepare split tracks
    hCCZ hCStep hHadamardSend hTerminalSend hSendCtx hCmd hCCZSend hWrap V lam C tape tr cut ambient first offsetBits gates reports
    B R s hPerm hRoster hJobs hDepth hAt hOffset hBounds hGates hReports hLen hClock hCut hAccepted hNext
  exact ⟨cmd,hRead,hExact⟩

end QSampVerif
