import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootedStep
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardFromRoster
import Theorems.Lem_QSampVerif_ProtocolTargetSeedFromRoster
import Theorems.Lem_QSampVerif_ProtocolTargetTypedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetChartTransport

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 14500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- The actual assembled target callbacks preserve the typed live
chart at each successful gate, and every prefix fits the public bound.
The input chart comes from the exact accepted preparation records. -/
theorem targetActualTypedReplay {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {clock : Str → ℕ}
    (hContextAt : TargetFrontContextSpec clock bank context) (hSeedAt : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (ambient bits base sourceRounds first offsetBits gates reports : ℕ)
    (tapes keys : List Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := protocolPreparationJobs lam C
    let view := V.view x tape tr
    ∀ (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v) (hLen : jobs.length = tapes.length),
      let π := flatTrapPermutation R.π
      let plans := preparationRosterPlans v depth bits π jobs tapes
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let reveals := preparationRosterRevealRows v depth bits π jobs tapes
      let roster := preparationSelectedRosterBank v base jobs reveals copies keys
      ∀ (hData : base+mbqcPlanVertices plans ≤ ambient)
        (hKeys : (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length),
        (∀ d ∈ keys,d.length ≤ 2) →
        R.jobs = jobs → R.roster = roster → 0 < depth →
        R.stateAt split tracks first (V.msgBound x) tr = some s →
        retained view = encOpt (some s.verifierState.code) →
        bank view = tup [wireList (List.ofFn π),tup roster] →
        offset x = unary offsetBits →
        bounds x = tup [unary ambient,unary gates,unary reports] →
        clock x ≤ tr.length →
        let global := preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys
        let complete := targetCompletedLogicalGates lam C (tr.length-clock x)
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
        let instructions := targetLiveCompiledInstructions lam C complete (tup [context view,retained view])
        let current (i : ℕ) := (instructions.take i).foldl (targetLiveAdvance advance) (some (seed view))
        (∀ i ≤ complete, ∀ state ∈ current i,
          ∃ (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
            (targetInstructionRosterBase lam C i) jobs)
            (liveKeys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)), state = tup (chart.rows global liveKeys)) ∧
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤
            targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) ambient) ∧
        ((current complete).isSome = true → ∀ i ≤ complete, (current i).isSome = true) := by
  intro x μ v depth jobs view R s hLen π plans copies reveals roster hData hKeys hDigits hJobs hRoster hDepth hs hRetained hBank
    hOffset hBounds hTime global complete advance instructions current
  have hContext : context view = tup [view,unary (7^v),unary (3*7^v),unary (4^depth),wireList (List.ofFn π),tup roster,unary (clock x)] :=
    hContextAt V lam C tape tr _ _ hBank
  obtain ⟨startKeys,hStart⟩ := targetSeedFromAcceptedRoster hSeedAt v depth bits base ambient sourceRounds lam C V tape tr (clock x)
    π tapes keys hLen hData hKeys hDigits hContext
  have hCount := targetCompletedLogicalGates_le lam C (tr.length-clock x)
  have hBankR : bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
    rw [hRoster]
    exact hBank
  refine targetLiveCompiledTrajectory lam C (tup [context view,retained view]) global (seed view) complete hCount
    ⟨targetInitialLiveGeometry v depth lam C,startKeys,hStart⟩ ?_
  intro i hi chart liveKeys state hState
  have hWindow := targetReadWindow_complete lam C (tr.length-clock x) i hi
  cases hGate : (compiledTargetWord lam C)[i] with
  | h q =>
    obtain ⟨L,hLeaf,hFit,hWidths,hWord,hWires⟩ :=
      targetHadamardFromAcceptedRoster v depth bits base ambient sourceRounds lam C π tapes keys hLen hData hKeys i q hGate
    have hClock : clock x+targetReadGateStart lam C i.val < tr.length := by
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at hWindow
      omega
    have hNext := targetHadamardStep_preservesTypedChart hHStep hHadamard i q hGate chart global liveKeys
      L keys roster hLeaf hFit hWidths hDigits hWord (hWires ⟨1,by decide⟩) V tape tr (clock x) R.π (retained view) state hClock hContext
    apply hNext
    change targetVerifierOption ((if PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] then cStep else hStep) _) = _ at hState
    rw [hGate,PhysicalEmitter.gateTag] at hState
    exact hState
  | ccz a b c =>
    let operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)) := ![a,b,c]
    let operand := targetCCZOperandEmbedding lam C i operands hGate
    have hOperand : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2) := hGate
    let k := targetCCZRootOrdinal lam C i.val
    have hRoot : (cczRootJobIndices R.jobs)[k]? = some (targetInstructionRosterBase lam C i.val) := by
      rw [hJobs]
      exact targetCCZRootOrdinal_at lam C i operand hOperand
    obtain ⟨hk,hIndex⟩ := List.getElem?_eq_some_iff.mp hRoot
    let root := R.rootAt ⟨k,hk⟩
    let P := root.layout
    let actual := cczGlobalJobs depth root.before root.after
    have hOriginal : jobs = actual := hJobs.symm.trans root.jobsEq
    have hBefore : targetInstructionRosterBase lam C i.val = root.before.length := hIndex.symm.trans root.prefixLength.symm
    have hRoster' : roster = P.roster := hRoster.symm.trans root.rosterEq.symm
    let rootGlobal := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      actual P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    have hPlaces : ∀ a, global a = rootGlobal (transportPreparedRosterAddress hOriginal a) :=
      preparationRosterWire_transport v depth ambient hOriginal bits base sourceRounds P.bits P.base P.sourceRounds
        π P.π tapes keys P.tapes P.keys hLen P.tapes_length hData P.dataFits hKeys P.keysFit hRoster'
    let rootChart := chart.transport hOriginal hBefore
    have hRows : rootChart.rows rootGlobal liveKeys = chart.rows global liveKeys :=
      chart.transport_rows hOriginal hBefore global rootGlobal hPlaces liveKeys
    have hClock : clock x+targetReadGateStart lam C i.val+10 ≤ tr.length := by
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hWindow
      omega
    let cut := targetInstructionRosterBase lam C (i.val+1)
    have hCut : root.before.length+cczEvaluationJobs.length ≤ cut := by
      change root.before.length+cczEvaluationJobs.length ≤ targetInstructionRosterBase lam C (i.val+1)
      rw [targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag,gatePreparationJobs,List.length_append,← hBefore]
      omega
    have hStepState : targetVerifierOption (cStep (tup [tup [tup [context view,retained view],unary i.val],tup (chart.rows global liveKeys)])) =
        some state := by
      change targetVerifierOption ((if PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] then cStep else hStep) _) = _ at hState
      rw [hGate,PhysicalEmitter.gateTag] at hState
      exact hState
    rw [hRetained,← hRows] at hStepState
    obtain ⟨next,pads,hNext⟩ := targetCCZRootedStep_preservesTypedChart hContextAt hRoots hPrepare V lam C tape tr
      first offsetBits gates reports cut split tracks hCCZ hCStep i operand hOperand R hJobs hDepth s rootChart liveKeys state
      hs hOffset hBankR hCut hClock hBounds hStepState
    have hBack : ∀ a, rootGlobal a = global (transportPreparedRosterAddress hOriginal.symm a) :=
      preparationRosterWire_transport v depth ambient hOriginal.symm P.bits P.base P.sourceRounds bits base sourceRounds
        P.π π P.tapes P.keys tapes keys P.tapes_length hLen P.dataFits hData P.keysFit hKeys hRoster'.symm
    exact ⟨next.transport hOriginal.symm rfl,pads,hNext.trans (congrArg tup (next.transport_rows hOriginal.symm rfl rootGlobal global hBack pads)).symm⟩

end QSampVerif
