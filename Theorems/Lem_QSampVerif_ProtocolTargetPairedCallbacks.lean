import Theorems.Lem_QSampVerif_ProtocolTargetPairedDispatch
import Theorems.Lem_QSampVerif_ProtocolTargetPairedOutput

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- On an original accepted Section 10 state, the verifier's target
messages and decoded output factor through the common typed roster,
private order table, and clipped target reports. -/
theorem targetCallbacks_eq_of_pairedReplay
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal command send sendContext : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hHadamardSend : TargetHadamardSendSpec context bounds hadamard) (hTerminal : TargetTerminalSendSpec context bounds terminal)
    (hSendContext : TargetFrontContextSpec clock bank sendContext) (hCmd : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hWrap : ∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
      ccz args = send (tup [args,retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    let total (tr : List (Str × Str)) := targetCompletedLogicalGates lam C (tr.length-clock x)
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions (view : Str) (tr : List (Str × Str)) :=
      targetLiveCompiledInstructions lam C (total tr) (tup [context view,retained view])
    let current (view : Str) (tr : List (Str × Str)) :=
      (instructions view tr).foldl (targetLiveAdvance advance) (some (seed view))
    let fit (view : Str) (tr : List (Str × Str)) := ∀ pre : List (Bool × Str), pre <+: instructions view tr →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ targetLiveTableCapacity logical (3*7^v) ambient
    let finished (tr : List (Str × Str)) := protocolTargetTerminalStart (clock x) lam C+(targetTerminalWires lam C).length ≤ tr.length
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      R.stateAt split tracks first (V.msgBound x) left = some s →
      R.stateAt split tracks first (V.msgBound x) right = some s →
      retained viewL = encOpt (some s.verifierState.code) → retained viewR = encOpt (some s.verifierState.code) →
      bank viewL = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      bank viewR = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      clock x ≤ left.length → left.length = right.length →
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      protocolDistillationOrderTable lam C offsetBits leftTape = protocolDistillationOrderTable lam C offsetBits rightTape →
      (∀ j, clock x ≤ j → (left.getD j ([],[])).2.take (V.msgBound x) = (right.getD j ([],[])).2.take (V.msgBound x)) →
      (fit viewL left → finished left → TargetFinalOutputOnLiveTable (ambient := ambient) V lam C (clock x) leftTape left R.π (current viewL left)) →
      (fit viewR right → finished right → TargetFinalOutputOnLiveTable (ambient := ambient) V lam C (clock x) rightTape right R.π (current viewR right)) →
      (fit viewL left → ∀ r : Fin (targetReadRounds lam C).length, clock x+r.val = left.length →
        V.next viewL = ((current viewL left).map fun live =>
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [viewL,live])).getD []) →
      (fit viewR right → ∀ r : Fin (targetReadRounds lam C).length, clock x+r.val = right.length →
        V.next viewR = ((current viewR right).map fun live =>
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [viewR,live])).getD []) →
      (finished left → V.output viewL = V.output viewR) ∧
      ∀ r : Fin (targetReadRounds lam C).length, clock x+r.val = left.length → V.next viewL = V.next viewR := by
  intro x μ v depth logical viewL viewR total advance instructions current fit finished B R s hPerm hRoster hJobs hDepth
    hStateL hStateR hRetainedL hRetainedR hBankL hBankR hOffset hBounds hClock hLen hGates hReports hOrders hRaw
    hOutputL hOutputR hNextL hNextR
  have hClockR := hClock.trans_eq hLen
  obtain ⟨hLeft,hFitL,_⟩ := targetActualTypedReplay_layout (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare
    split tracks hCCZ hCStep V lam C leftTape left ambient first offsetBits gates reports B R s hPerm hRoster hJobs hDepth
    hStateL hRetainedL hBankL hOffset hBounds hClock
  obtain ⟨_,hFitR,_⟩ := targetActualTypedReplay_layout (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare
    split tracks hCCZ hCStep V lam C rightTape right ambient first offsetBits gates reports B R s hPerm hRoster hJobs hDepth
    hStateR hRetainedR hBankR hOffset hBounds hClockR
  have hTotal : total right = total left := congrArg (fun n => targetCompletedLogicalGates lam C (n-clock x)) hLen.symm
  have hCurrent : current viewL left = current viewR right := by
    have he := targetActualTypedReplay_paired (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare split tracks
      hCCZ hCStep V lam C leftTape rightTape left right ambient first offsetBits gates reports B R s hPerm hRoster hJobs hDepth
      hStateL hStateR hRetainedL hRetainedR hBankL hBankR hOffset hBounds hClock hLen hOrders hRaw
    change ((targetLiveCompiledInstructions lam C (total left) (tup [context viewR,retained viewR])).foldl
      (targetLiveAdvance advance) (some (seed viewR))) = current viewL left at he
    rw [← hTotal] at he
    exact he.symm
  have hTyped (state : Str) (hState : state ∈ current viewL left) :
      ∃ (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C (total left)) (protocolPreparationJobs lam C))
        (pads : Fin logical → Pad (Positions v)), state = tup (chart.rows B.place pads) := by
    apply hLeft (total left) le_rfl state
    change state ∈ ((instructions viewL left).take (total left)).foldl (targetLiveAdvance advance) (some (seed viewL))
    have hLengths : (instructions viewL left).length = total left := by
      simp only [instructions,targetLiveCompiledInstructions,List.length_map,List.length_range]
    rw [List.take_of_length_le hLengths.le]
    exact hState
  constructor
  · intro hFinished
    have hFinishedR : finished right := hFinished.trans_eq hLen
    exact targetFinalOutput_eq_of_paired_live V lam C (clock x) (total left) leftTape rightTape left right R.π _ _ B
      (hOutputL hFitL hFinished) (hOutputR hFitR hFinishedR) hCurrent hTyped (fun j hj => hRaw j ((Nat.le_add_right ..).trans hj))
  · intro r hRound
    have hRoundR := hRound.trans hLen
    rw [hNextL hFitL r hRound,hNextR hFitR r hRoundR,← hCurrent]
    cases hState : current viewL left with
    | none => rfl
    | some state =>
      obtain ⟨chart,pads,hChart⟩ := hTyped state (by rw [hState]; simp)
      have hCount : total left = targetCompletedLogicalGates lam C r.val := by
        change targetCompletedLogicalGates lam C (left.length-clock x) = targetCompletedLogicalGates lam C r.val
        rw [← hRound,Nat.add_sub_cancel_left]
      let hCut := congrArg (targetInstructionRosterBase lam C) hCount
      let typed := chart.transport rfl hCut
      have hRows : state = tup (typed.rows B.place pads) :=
        hChart.trans ((congrArg tup (chart.transport_rows rfl hCut B.place B.place (fun _ => rfl) pads)).symm)
      simp only [Option.map_some,Option.getD_some,hRows]
      exact targetDispatch_eq_of_paired_chart hContext hRoots hPrepare split tracks hHadamardSend hTerminal hSendContext
        hCmd hSend hWrap V lam C leftTape rightTape left right ambient first offsetBits gates reports r B R s typed pads
        hPerm hRoster hJobs hDepth hStateL hStateR hRetainedL hRetainedR hBankL hBankR hOffset hBounds hGates hReports hLen hOrders hRaw

end QSampVerif
