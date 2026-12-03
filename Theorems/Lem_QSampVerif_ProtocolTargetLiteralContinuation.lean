import Theorems.Lem_QSampVerif_ProtocolTargetLiteralHadamard
import Theorems.Lem_QSampVerif_ProtocolTargetLiteralCCZ
import Theorems.Lem_QSampVerif_ProtocolTargetLiteralTerminal
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledContinuation

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical
attribute [local irreducible] protocolScale

/-- At the actual completed preparation history, the frozen physical
and classical initialization supplies the first literal invariant. -/
theorem targetLiteralGateState_initial {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds : ℕ) {v depth lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin P.n)
    (resource : Fin (compiledTargetWord lam C).length → QState P.n)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin P.n))
    (π : Equiv.Perm (Positions v)) (live : Transcript → ℕ → Option Str)
    (base : Transcript) (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (φ : QState P.n)
    (hLive : live base 0 = some (tup ((targetInitialLiveGeometry v depth lam C).rows global pads)))
    (hPhysical : TargetPhysicalBoundary global resource support π 0 (targetInitialLiveGeometry v depth lam C) pads φ)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false) :
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    TargetLiteralGateState M P gates reports rounds global resource support π live base 0 base
      (appendZeroState φ work ∘ xorBits carried) := by
  intro work
  refine ⟨⟨[],by simp⟩,?_,targetInitialLiveGeometry v depth lam C,pads,φ,carried,hLive,hPhysical,hCore,rfl⟩
  exact (Nat.add_zero base.length).symm

/-- The original shared interpreter follows the exact compiled Born law
on a completed prefix with the initialized frozen resource product.
Every compiled H and CCZ transfers its full mass using the literal
verifier and the original recorded keys. -/
theorem targetLiteralContinuation_compiledLaw
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {command send sendContext hadamard ccz terminal : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    (hSendH : TargetHadamardSendSpec context bounds hadamard)
    (hSendZ : TargetTerminalSendSpec context bounds terminal)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) (hCap : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (base : Transcript)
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
    let wires := targetTerminalWires lam C
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M ambient gates reports) rfl rounds
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    base.length = clock x → base.length = P.steps.length+startOfTarget →
    startOfTarget+(targetReadRounds lam C).length ≤ rounds →
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ tr, base <+: tr →
        R.stateAt split tracks first (V.msgBound x) tr = some state ∧
        retained (V.view x tape tr) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      reports ≤ V.msgBound x →
      (∀ tr, base <+: tr → ∀ table,
        live tr (targetCompletedLogicalGates lam C (tr.length-clock x)) = some table →
        ∀ r : Fin (targetReadRounds lam C).length, clock x+r.val = tr.length →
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
        (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
        (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state
          (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C offsetBits tape))
          (resource i) (support i)) →
        TargetResourceWithin B.place support →
        (∀ g (x y : Qubits ambient), (∀ w ∈ support g, x w = y w) → resource g x = resource g y) →
        ∀ ψ : QState Q.n,
          TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base 0 base ψ →
          (∀ j : Fin rounds, startOfTarget ≤ j.val →
            (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux ψ) →
          ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample
            (P.steps.length+startOfTarget) (targetReadRounds lam C).length base ψ =
            bornWeight ψ * compiledTargetLaw lam C sample := by
  intro x μ v depth gates reports P ambient n wires Q next answer live hBase hAbsolute hTotal B R state hJobs hDepth
    hPerm hRoster hAt hOffset hBounds hReports hDispatch hAnswer resource support hFrozen hWithin hSupport ψ hInit hFresh sample
  let clean (i : ℕ) (ψ : QState Q.n) := ∀ j : Fin rounds, startOfTarget+targetReadGateStart lam C i ≤ j.val →
    (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux ψ
  let good (i : Fin (n+1)) (tr : Transcript) (ψ : QState Q.n) :=
    TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base i.val tr ψ ∧ clean i.val ψ
  apply targetContinuation_compiledLaw Q next answer lam C (P.steps.length+startOfTarget) good _ _ base ψ ⟨hInit,hFresh⟩ sample
  · intro i tr ψ hGood
    let start := startOfTarget+targetReadGateStart lam C i.val
    let stop := startOfTarget+targetReadGateStart lam C (i.val+1)
    let cut := P.steps.length+start
    let count := stop-start
    dsimp only [Fin.val_castSucc,Fin.val_succ]
    have hCount : (P.steps.length+startOfTarget+targetReadGateStart lam C (i.val+1))-
        (P.steps.length+startOfTarget+targetReadGateStart lam C i.val) = count := by unfold count start stop; omega
    have hCut : P.steps.length+startOfTarget+targetReadGateStart lam C i.val = cut := by unfold cut start; omega
    rw [hCount,hCut]
    have hStop : stop ≤ rounds := by
      have h : targetReadGateStart lam C (i.val+1) ≤ (targetReadRounds lam C).length := by
        rw [targetReadRounds_length_eq]
        exact (targetReadGateStart_mono lam C (Nat.succ_le_of_lt i.isLt)).trans (Nat.le_add_right ..)
      exact (Nat.add_le_add_left h _).trans hTotal
    have hStart : start ≤ stop := Nat.add_le_add_left (targetReadGateStart_mono lam C (Nat.le_succ i.val)) _
    have hAdd : start+count = stop := Nat.add_sub_of_le hStart
    let post := fun history η => TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base (i.val+1) history η
    have hTransfer := sharedEval_good_mass_with_futureWork M P gates reports rounds next cut count tr ψ post
      (fun j hj => hGood.2 j (by
        change startOfTarget+targetReadGateStart lam C i.val ≤ j.val
        change P.steps.length+start+count ≤ P.steps.length+j.val at hj
        exact (Nat.le_add_right start count).trans (Nat.le_of_add_le_add_left (by rwa [Nat.add_assoc] at hj))))
    have hPred (history) (η : QState Q.n) :
        good i.succ history η ↔ post history η ∧ ∀ j : Fin rounds, cut+count ≤ P.steps.length+j.val →
          (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux η := by
      change (post history η ∧ clean (i.val+1) η) ↔ _
      have hClock (j : Fin rounds) : cut+count ≤ P.steps.length+j.val ↔ stop ≤ j.val := by
        dsimp only [cut]
        rw [Nat.add_assoc,hAdd,Nat.add_le_add_iff_left]
      exact ⟨fun h => ⟨h.1,fun j hj => h.2 j ((hClock j).mp hj)⟩,
        fun h => ⟨h.1,fun j hj => h.2 j ((hClock j).mpr hj)⟩⟩
    have hSums :
        (∑ path : Path Q cut count,
          let leaf := adaptivePath Q next cut count path tr ψ
          @ite ℝ (good i.succ leaf.1 leaf.2) (Classical.propDecidable _) (bornWeight leaf.2) 0) =
        ∑ path : Path Q cut count,
          let leaf := adaptivePath Q next cut count path tr ψ
          if post leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
      refine Eq.trans ?_ hTransfer.symm
      apply Finset.sum_congr rfl
      intro path _
      let leaf := adaptivePath Q next cut count path tr ψ
      change @ite ℝ (good i.succ leaf.1 leaf.2) (Classical.propDecidable _) (bornWeight leaf.2) 0 =
        if post leaf.1 leaf.2 ∧ (∀ j : Fin rounds, cut+count ≤ P.steps.length+j.val →
          (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux leaf.2)
        then bornWeight leaf.2 else 0
      by_cases h : good i.succ leaf.1 leaf.2
      · rw [if_pos h,if_pos ((hPred _ _).mp h)]
      · rw [if_neg h,if_neg (fun hp => h ((hPred _ _).mpr hp))]
    refine le_trans ?_ hSums.symm.le
    have hRead (history : Transcript) (hPre : base <+: history) (s : ℕ)
        (hs : s < (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length)
        (table : Str) (hLive : live history i.val = some table)
        (hLength : history.length = clock x+targetReadGateStart lam C i.val+s)
        (r : Fin (targetReadRounds lam C).length) (hr : r.val = targetReadGateStart lam C i.val+s) :
        V.next (V.view x tape history) =
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [V.view x tape history,table]) := by
      have hI : targetCompletedLogicalGates lam C (history.length-clock x) = i.val := by
        rw [hLength,Nat.add_assoc,Nat.add_sub_cancel_left]
        exact targetCompletedLogicalGates_atRead lam C i s hs
      apply hDispatch history hPre table
      · rwa [hI]
      · rw [hLength,hr,Nat.add_assoc]
    rcases hFrozen i with ⟨q,hGate,pads,hActive,hResource,hPads⟩ | ⟨operand,hGate,frozen,hResource,hActive⟩
    · have hOne : count = 1 := by
        unfold count start stop
        rw [targetReadGateStart_succ lam C i,hGate]
        change startOfTarget+(targetReadGateStart lam C i.val+1)-(startOfTarget+targetReadGateStart lam C i.val) = 1
        omega
      have hFit : start+1 ≤ rounds := by rw [← hOne,hAdd]; exact hStop
      have hKnown (table : Str) (hTable : live tr i.val = some table) :
          ∀ r : Fin (targetReadRounds lam C).length, r.val = targetReadGateStart lam C i.val →
          V.next (V.view x tape tr) =
            TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [V.view x tape tr,table]) := by
        have hZero : 0 < (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length := by
          rw [hGate]
          exact Nat.zero_lt_succ 0
        have hLen : tr.length = clock x+targetReadGateStart lam C i.val+0 := by
          rw [Nat.add_zero,← hBase]
          exact hGood.1.2.1
        intro r hr
        exact hRead tr hGood.1.1 0 hZero table hTable hLen r (hr.trans (Nat.add_zero _).symm)
      rw [hOne]
      exact targetLiteralHadamard_full_mass hContext hSeed hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep hSendH
        M V Pprep hCap lam C tape base tr i q hGate first offsetBits rounds startOfTarget hDecoder
        hBase hAbsolute hFit B R state hPerm hRoster hJobs hDepth hAt hOffset hBounds hKnown resource support pads hWithin hSupport hActive hResource hPads ψ
        hGood.1 (hGood.2 _ le_rfl)
    · have hTen : count = 10 := by
        unfold count start stop
        rw [targetReadGateStart_succ lam C i,hGate]
        change startOfTarget+(targetReadGateStart lam C i.val+10)-(startOfTarget+targetReadGateStart lam C i.val) = 10
        omega
      have hFit : start+10 ≤ rounds := by rw [← hTen,hAdd]; exact hStop
      have hStage (history : Transcript) (hPre : base <+: history) (j : Fin 10) (table : Str) :
          live history i.val = some table → history.length = clock x+targetReadGateStart lam C i.val+j.val →
          ∀ r : Fin (targetReadRounds lam C).length, r.val = targetReadGateStart lam C i.val+j.val →
            V.next (V.view x tape history) =
              TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [V.view x tape history,table]) :=
        hRead history hPre j.val (by rw [hGate]; exact j.isLt) table
      rw [hTen]
      exact targetLiteralCCZ_full_mass hContext hSeed hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep hCommand hSendContext hSend hWrap
        M V Pprep hCap lam C tape base tr i operand hGate first offsetBits rounds startOfTarget hDecoder
        hBase hAbsolute hFit B R state hPerm hRoster hJobs hDepth hAt hOffset hBounds hStage resource support hWithin hSupport frozen hResource hActive ψ
        hGood.1 (fun j => hGood.2 _ (Nat.le_add_right ..))
  · intro past ψ hGood sample
    have hFit : startOfTarget+targetReadGateStart lam C n+wires.length ≤ rounds := by
      rw [Nat.add_assoc]
      change startOfTarget+(targetReadGateStart lam C (compiledTargetWord lam C).length+(targetTerminalWires lam C).length) ≤ rounds
      rw [← targetReadRounds_length_eq]
      exact hTotal
    have hFinal (tr : Transcript) (hPrefix : base <+: tr) (j : Fin wires.length) (table : Str)
        (hLive : live tr n = some table) (hLen : tr.length = clock x+targetReadGateStart lam C n+j.val)
        (r : Fin (targetReadRounds lam C).length) (hr : r.val = targetReadGateStart lam C n+j.val) :
        V.next (V.view x tape tr) =
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [V.view x tape tr,table]) := by
      have hN : targetCompletedLogicalGates lam C (tr.length-clock x) = n := by
        apply targetCompletedLogicalGates_terminal
        rw [hLen,Nat.add_assoc,Nat.add_sub_cancel_left]
        exact Nat.le_add_right ..
      apply hDispatch tr hPrefix table
      · rwa [hN]
      · rw [hLen,hr,Nat.add_assoc]
    have hLaw := targetLiteralTerminal_compiledLaw hContext hSeed hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep hSendZ
      M V Pprep hCap lam C tape base past first offsetBits rounds startOfTarget hDecoder hBase hAbsolute hFit B R state
      hPerm hRoster hJobs hDepth hAt hOffset hBounds hReports hFinal hAnswer resource support ψ hGood.1 hGood.2 (some sample)
    rw [Nat.add_assoc]
    exact hLaw.ge

end QSampVerif
