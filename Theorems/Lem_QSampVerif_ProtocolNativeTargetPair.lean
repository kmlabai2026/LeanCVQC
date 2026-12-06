import Theorems.Lem_QSampVerif_ProtocolCCZNativePair
import Theorems.Lem_QSampVerif_ProtocolTargetCCZViewRuntime
import Theorems.Lem_QSampVerif_ProtocolNativeCCZCommandPath
import Theorems.Lem_QSampVerif_ProtocolTargetCompactPath
import Theorems.Lem_QSampVerif_ProtocolPostBellSuffix
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalRuntimeSpec

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram TrapCode TriorthogonalCCZ UnaryTupleArithmetic Distillation RealCompilerLayout

attribute [local irreducible] protocolScale


/-- Locate the original preparation coins using the public verifier
clock and the actual suffix coin budget. -/
theorem protocolNativeTargetOffset_polytime {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : front.IsPPT) (hSpec : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C, f (commonInput lam C) = offset (commonInput lam C) := by
  obtain ⟨coins,hCoins,hc⟩ := protocolPreparationCoinLen_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  refine ⟨fun x => subtract (tup [unary (front.coinLen x),coins x]),
    hSubtract.comp (hFront.2.2.2.1.tup2 hCoins),?_⟩
  intro lam C
  have h := hSpec lam C []
  obtain ⟨_,_,_,_,hoff,_,_,hCoin,_,_⟩ := h
  change subtract (tup [unary (front.coinLen (commonInput lam C)),coins (commonInput lam C)]) = _
  rw [hc]
  change subtract (input (![front.coinLen (commonInput lam C),(protocolPreparationCoinWidths lam C).sum] : Fin 2 → ℕ)) = _
  rw [hs]
  change unary (front.coinLen (commonInput lam C)-(protocolPreparationCoinWidths lam C).sum) = _
  rw [hCoin,Nat.add_sub_cancel]
  exact hoff.symm

/-- The actual polynomial-time verifier and honest prover through the
compiled target word. The native commands and feedback use the same
original preparation roster, Section 10 state, and private tape. -/
theorem protocolNativeTargetPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ (front beforeCCZ prior V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str)
      (family : ℕ → TargetCircuit → PublicSource)
      (context seed hadamardStep cczStep : Str → Str) (capacity : Str → ℕ)
      (decode : Str → Str) (M : TM2ComputableInPolyTime (id : Str → Str) id decode) (alphabet : ∀ k, Fintype (M.tm.Γ k)),
      letI := alphabet
      front.IsPPT ∧ prior.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧ ProtocolSharedEvalFits V Pprep ∧
      ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank ∧
      ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks ∧
      (∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
        sample.length = (targetTerminalWires lam C).length) ∧
      (∀ n g r (E : EvalCircuit) (hFit : E.N ≤ n),
        decode (NativeProgramEncoding.evalProgram n g r E hFit) = NativeProgramEncoding.rawEvalProgram n g r E hFit) ∧
      (∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
        S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
        ProtocolPreparationCompleteBound front Pprep lam C ε) ∧
      (∀ lam C, let x := commonInput lam C
        prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
        V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughTargetRounds lam C)) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr)) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) ∧
      (∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let start := prior.rounds x
        let accepted := (prior.output (prior.view x tape (tr.take start))).isSome
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cczStep else hadamardStep) (tup [payload,table]))
        let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
          (tup [context view,retained view])
        let current := instructions.foldl (targetLiveAdvance advance) (some (seed view))
        (accepted = false → V.output view = none) ∧
        ((∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
          (current = none → V.output view = none) ∧
          ∀ (roster : List Str),
            let μ := protocolScale lam C.encode.length
            let v := Nat.clog 3 (μ^3)
            ∀ (π : Equiv.Perm (Positions v))
              (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin (Pprep lam C).n)
              (key : Fin (targetTerminalWires lam C).length → Pad (Positions v))
              (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
              (hRounds : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length),
              current = some (tup live) →
              bank view = tup [wireList (List.ofFn (flatTrapPermutation π)),tup roster] →
              (∀ i : Fin (targetTerminalWires lam C).length,
                live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (key i)) →
              let raw (i : Fin (targetTerminalWires lam C).length) :=
                (tr[protocolTargetTerminalStart start lam C+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x)
              let answers := List.ofFn fun i => if 3*7^v ≤ (raw i).length then
                MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
              else none
              V.output view = if accepted then targetTerminalOutput answers else none)) ∧
      TargetFrontContextSpec prior.rounds bank context ∧ TargetInitialFromViewSpec context seed ∧
      (∀ lam C tape tr perm roster,
        let x := commonInput lam C
        let view := V.view x tape tr
        let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
        bank view = tup [perm,tup roster] →
        capacity view = targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) (Pprep lam C).n) ∧
      ∃ hadamard ccz terminal bounds : Str → Str,
      (∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
        unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) ∧
      TargetHadamardSendSpec context bounds hadamard ∧ TargetTerminalSendSpec context bounds terminal ∧
      (∃ roots offsetOf prepare feedback command send sendContext : Str → Str,
        TargetFrontContextSpec prior.rounds bank sendContext ∧
        (∀ lam C, offsetOf (commonInput lam C) = offset (commonInput lam C)) ∧
        TargetCCZRootFromViewSpec roots ∧ TargetCCZPrepareRequestSpec roots offsetOf prepare ∧
        TargetCCZTranscriptAdvanceSpec split tracks feedback ∧ TargetCCZTranscriptCommandSpec split tracks command ∧
        TargetCCZAdvanceFromViewSpec prepare feedback bounds cczStep ∧ TargetCCZSendFromViewSpec sendContext prepare command bounds send ∧
        ∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
          ccz args = send (tup [args,retained view])) ∧
      (∃ hadamardFeedback : Str → Str, TargetHadamardTranscriptAdvanceSpec hadamardFeedback ∧
        ∀ ctx state i live, hadamardStep (tup [tup [tup [ctx,state],unary i],live]) =
          hadamardFeedback (tup [tup [ctx,unary i],live])) ∧
      (∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let start := prior.rounds x
        let accepted := (prior.output (prior.view x tape (tr.take start))).isSome
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cczStep else hadamardStep) (tup [payload,table]))
        let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
          (tup [context view,retained view])
        let current := instructions.foldl (targetLiveAdvance advance) (some (seed view))
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
          (∀ (i : Fin (targetReadRounds lam C).length), start+i.val = tr.length →
            V.next view = if accepted then (current.map fun s =>
              TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[i] (tup [view,s])).getD [] else [])) ∧
      V.msgBound = prior.msgBound ∧ ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase ∧
      (∀ lam C tape tr,
        let x := commonInput lam C
        (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) ∧
      ProtocolHonestPreparationImplementation S family Pprep physicalBase ∧
      (∀ lam C, ProtocolEvalCommandSpec V lam C (front.rounds (commonInput lam C)+1) (Pprep lam C).n
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) ∧
      ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank ∧
      ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained ∧
      ProtocolFourGadgetActivePathSpec front beforeCCZ Pprep offset physicalBase ∧
      ProtocolCCZActivePathSpec front beforeCCZ prior Pprep offset physicalBase ∧
      ProtocolTargetCompactCommandSpec V prior Pprep offset physicalBase ∧
      (∀ lam C, ProtocolEvalCommandSpecWith V lam C (front.rounds (commonInput lam C)+1) (Pprep lam C).n
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
        (fun tape _ _ cmd => ProtocolPreparationPlaced offset physicalBase lam C tape cmd)) ∧
      ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained ∧
      ProtocolNativeSourceSuffixCallbacks S b V suffix offset family ∧
      ProtocolPostBellSuffixCallbacks S b V suffix offset family ∧
      ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true ∧
      ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank ∧
      ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks ∧
      ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks := by
  obtain ⟨front,beforeCCZ,prior,Pprep,Pbefore,suffix,setup,offset,config,encodeSource,geometry,physicalBase,bank,bounds,
    state,decode,check,family,M,alphabet,hFront,hBeforeCCZ,hPrior,hPrep,hPBefore,hState,hBounds,hBank,hGeo,hBase,
    hFrontSpec,hAuth,hMsg,hCoin,hDecode,hSize,hFirst,hBefore,hAccept,hComplete,hRun,hFits,hContinuations,hPreparationLayout,hImpl,hFourQuotient,hCCZQuotient,hFourActive,hCCZActive,hOriginalFour⟩ := protocolNativeCCZPair hS b split tracks
  let _ := alphabet
  have hClock (lam : ℕ) (C : TargetCircuit) : prior.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolThroughCCZRounds lam C := by
    rw [(hSize lam C).1]
    exact (hSize lam C).2.2.1
  have hBoundsAt (lam : ℕ) (C : TargetCircuit) := (hSize lam C).2.2.2.2.2
  obtain ⟨context,hContext,hContextAt⟩ := targetFrontContext_polytime hPrior.2.2.1 hBank
  obtain ⟨roots,hRoots,hRootsAt⟩ := targetCCZRootFromView_polytime
  obtain ⟨offsetOf,hOffset,hOffsetAt⟩ := protocolNativeTargetOffset_polytime hFront hFrontSpec
  obtain ⟨prepare,hPrepare,hPrepareAt⟩ := targetCCZPrepareRequest_polytime hRoots hOffset
  obtain ⟨feedback,hFeedback,hFeedbackAt⟩ := targetCCZTranscriptAdvance_polytime split tracks
  obtain ⟨command,hCommand,hCommandAt⟩ := targetCCZTranscriptCommand_polytime split tracks
  obtain ⟨step,hStep,hStepAt⟩ := targetCCZAdvanceFromView_polytime hPrepare hFeedback hBounds
  obtain ⟨send,hSend,hSendAt⟩ := targetCCZSendFromView_polytime hContext hPrepare hCommand hBounds
  obtain ⟨V,P,readContext,seed,hStepModel,hadamard,ccz,terminal,capacity,hV,hP,hVMsg,hVCoin,hVSize,hCCZAt,hOutputWidth,hReadContext,hSeedAt,hHadamardAt,hTerminalAt,hHStepAt,hPublicCap,hRuntime⟩ :=
    protocolAppendTargetFromRetained Pprep hPrior hPrep M hBounds hBank hState hStep hSend hBoundsAt hClock
  have hFitsV : ProtocolSharedEvalFits V Pprep := by
    unfold ProtocolSharedEvalFits at hFits ⊢
    rw [hVMsg]
    exact hFits
  have hPriorAccepted (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
      let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true := by
    intro x hOutput
    cases hPriorState : prior.output (prior.view x tape (tr.take (prior.rounds x))) with
    | some y => rfl
    | none =>
      have hReject := (hRuntime lam C tape tr).2.1 (by
        change (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = false
        rw [hPriorState]
        rfl)
      change V.output (V.view x tape tr) = none at hReject
      rw [hReject] at hOutput
      cases hOutput
  have hTargetCompact : ProtocolTargetCompactCommandSpec V prior Pprep offset physicalBase := by
    intro lam C tape tr cut x core gates reports hLen hStart hCut hAccept
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let start := prior.rounds x
    let first := beforeCCZ.rounds x
    have hPriorRound : start = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
    have hVTotal : V.rounds x = start+(targetReadRounds lam C).length := (hVSize lam C).1
    have hDepth : 0 < depth := by
      have hμ : 0 < μ := by dsimp only [μ]; unfold protocolScale; omega
      apply Nat.clog_pos (by decide)
      have : 0 < μ^3 := pow_pos hμ _
      omega
    obtain ⟨hFeedbackModel,hHadamardFeedback,hHadamardStep⟩ := hHStepAt
    have hLater : start ≤ tr.length := hStart.trans hCut.le
    have hBefore : front.rounds x ≤ tr.length := by omega
    obtain ⟨hPrepPassed,R,s,hJobs,hAt⟩ := targetAcceptedPrior_fixed hContinuations hVMsg lam C tape tr hPriorRound hLater
      (hPriorAccepted lam C tape tr hAccept)
    have hWhole := hAt tr.length hLater le_rfl
    dsimp only at hWhole
    rw [List.take_length] at hWhole
    have hPrefix := hAt cut hStart hCut.le
    obtain ⟨layout,hPerm,hRoster,hOffsetActual,hActiveBase,hPlans⟩ := targetAcceptedLayout_fromFront_active hFrontSpec hAuth hPreparationLayout
      (hVMsg.trans hMsg) lam C tape tr R hBefore hPrepPassed hWhole.2.2
    have hOffsetOf : offsetOf x = unary (offset x).length := (hOffsetAt lam C).trans hOffsetActual
    have hSlots := protocolTargetSlots_fit lam C
    have hHist : (tr.take cut).length = cut := by rw [List.length_take,Nat.min_eq_left hCut.le]
    have hFinalCap := hPublicCap lam C tape tr _ _ hWhole.2.2
    have hPrefixCap := hPublicCap lam C tape (tr.take cut) _ _ hPrefix.2.2
    have hPassed : (prior.output (prior.view x tape (tr.take start))).isSome = true := hPriorAccepted lam C tape tr hAccept
    obtain ⟨cmd,hRead,hExact,hPlaced⟩ := targetCommand_onAcceptedCut_placed hReadContext hSeedAt hHadamardFeedback hHadamardStep hRootsAt hPrepareAt split tracks
      hFeedbackAt hStepAt hHadamardAt hTerminalAt hContextAt hCommandAt hSendAt hCCZAt V lam C tape tr cut core first
      (offset x).length gates reports layout R s hPerm hRoster.symm hJobs hDepth (by
        intro history hm
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl
        · exact hWhole
        · exact hPrefix)
      hOffsetOf (hBoundsAt lam C) hSlots.1 hSlots.2 (hLen.trans hVTotal) hStart hCut (by
        intro hFit
        have hF := hFit
        rw [← hFinalCap] at hF
        have hReject := ((hRuntime lam C tape tr).2.2 hF).2.1
        apply Option.isSome_iff_ne_none.mpr
        intro hNone
        have hBad := hReject hNone
        rw [hBad] at hAccept
        contradiction) (by
        intro hFit i hi
        have hF := hFit
        rw [← hPrefixCap] at hF
        have hClipped : (tr.take cut).take start = tr.take start := by
          rw [List.take_take,Nat.min_eq_left hStart]
        have hStepAt' := ((hRuntime lam C tape (tr.take cut)).2.2 (by simpa only [hHist] using hF)).1 i (hi.trans hHist.symm)
        dsimp only [start,x] at hClipped hPassed
        rw [hClipped,hPassed,if_pos rfl,hHist] at hStepAt'
        exact hStepAt')
    have hActiveCore := congrArg mbqcPlanVertices hPlans
    have hActiveFit := (hPreparationLayout lam C).2.2 tape
    refine ⟨cmd,hRead,by rw [hExact]; exact hFitsV.takeProgram lam C cmd.circuit cmd.dataFits,?_⟩
    exact ⟨hActiveFit,SharedEvalCommand.PlacedOn.wireOffset_congr hActiveBase hActiveCore cmd layout.dataFits hActiveFit hPlaced⟩
  have hCompactAll (lam : ℕ) (C : TargetCircuit) :
      ProtocolEvalCommandSpecWith V lam C (front.rounds (commonInput lam C)+1) (Pprep lam C).n
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
        (fun tape _ _ cmd => ProtocolPreparationPlaced offset physicalBase lam C tape cmd) := by
    let x := commonInput lam C
    have hBefore : beforeCCZ.rounds x ≤ prior.rounds x := by
      rw [(hSize lam C).2.1,(hSize lam C).2.2.1,protocolThroughCCZRounds]
      omega
    have hAfter : prior.rounds x ≤ V.rounds x := by rw [(hVSize lam C).1]; exact Nat.le_add_right ..
    exact hTargetCompact.appendTarget lam C (front.rounds x+1) (hContinuations.activePath hFourActive hCCZActive lam C hBefore)
      hAfter hVMsg (fun tape tr h => (hRuntime lam C tape tr).1 h) (hPriorAccepted lam C)
  have hTargetQuotient : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank state := by
    obtain ⟨_,hFeedbackModel,hHadamardStep⟩ := hHStepAt
    exact protocolTargetSuffixQuotient_of_replay hFrontSpec hAuth hPreparationLayout hContinuations hVMsg (hVMsg.trans hMsg)
      (fun lam C => ⟨(hSize lam C).2.2.1,(hVSize lam C).1⟩)
      hReadContext hSeedAt hFeedbackModel hHadamardStep hRootsAt hPrepareAt hOffsetAt hFeedbackAt hStepAt
      hHadamardAt hTerminalAt hContextAt hCommandAt hSendAt hCCZAt hBoundsAt hPublicCap hRuntime
  have hPriorClock (lam : ℕ) (C : TargetCircuit) :
      prior.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughCCZRounds lam C :=
    (hSize lam C).2.2.1
  have hFinalClock (lam : ℕ) (C : TargetCircuit) :
      V.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C := by
    rw [(hVSize lam C).1,hPriorClock lam C,protocolThroughTargetRounds]
    omega
  have hNextFront (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
      let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr) := by
    intro x h
    have hBound : front.rounds x ≤ prior.rounds x := by
      change front.rounds (commonInput lam C) ≤ prior.rounds (commonInput lam C)
      rw [hPriorClock lam C]
      omega
    exact ((hRuntime lam C tape tr).1 (h.trans_le hBound)).trans (hBefore lam C tape tr h)
  have hNativeSourceQuotient : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family :=
    protocolNativeSource_suffix_callbacks_paired hFrontSpec hAuth hPreparationLayout hContinuations
      hFourQuotient hCCZQuotient hTargetQuotient hVMsg (hVMsg.trans hMsg) (fun lam C => ⟨hPriorClock lam C,hFinalClock lam C⟩)
      (fun lam C tape tr h => (hRuntime lam C tape tr).1 h) hNextFront hPriorAccepted
  have hPrepared (omitOutgoing : Bool) : ProtocolPreparedLabelSuffixCallbacksWith S b front V suffix offset family omitOutgoing :=
    protocolPreparedLabelSuffixCallbacksWith_of_pair hFrontSpec hAuth hPreparationLayout hContinuations
      hFourQuotient hCCZQuotient hTargetQuotient hVMsg (hVMsg.trans hMsg) (fun lam C => ⟨hPriorClock lam C,hFinalClock lam C⟩)
      (fun lam C tape tr h => (hRuntime lam C tape tr).1 h) hPriorAccepted omitOutgoing
  have hPostBell (omitOutgoing : Bool) : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family omitOutgoing :=
    protocolPostBellSuffixCallbacksWith_of_pair hFrontSpec hAuth hPreparationLayout hContinuations hFourQuotient
      (hPrepared omitOutgoing) hVMsg (hVMsg.trans hMsg) (fun lam C => ⟨hPriorClock lam C,hFinalClock lam C⟩)
      (fun lam C tape tr h => (hRuntime lam C tape tr).1 h) hNextFront hPriorAccepted
  obtain ⟨hadamardFeedback,hHadamardFeedback,hHadamardStep⟩ := hHStepAt
  have hPrepareOnOffset : TargetCCZPrepareRequestSpec roots offset prepare := by
    intro W lam C tape tr i operand live hLive retained perm roster block width leaves start first magic hGate
      x view c base orders hOff hOrders hRoot
    exact hPrepareAt W lam C tape tr i operand live hLive retained perm roster block width leaves start first
      magic hGate ((hOffsetAt lam C).trans hOff) hOrders hRoot
  have hRaw : ProtocolTargetActualCallbacks V prior Pprep readContext bank state seed hStepModel step
      hadamard ccz terminal capacity := by
    intro lam C tape tr x view start complete beginZ advance instructions current wires v hPassed hCap
    obtain ⟨hNext,hOut⟩ := (hRuntime lam C tape tr).2.2 hCap
    refine ⟨?_,?_⟩
    · intro r hLen
      rw [hNext r hLen,hPassed,if_pos rfl]
      rfl
    · intro roster π live place key hLive hRounds hCurrent hBank hRows
      rw [hOut.2 roster π live place key hLive hRounds hCurrent hBank hRows,hPassed,if_pos rfl]
  have hAbsent : ProtocolTargetRejectsAbsent V prior readContext state seed hStepModel step capacity := by
    intro lam C tape tr x view n advance instructions hFit
    exact ((hRuntime lam C tape tr).2.2 hFit).2.1
  have hRuntimeSpec : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank state readContext seed split tracks :=
    ⟨roots,prepare,feedback,bounds,hStepModel,step,hadamardFeedback,command,send,context,hadamard,ccz,terminal,capacity,
      hHadamardFeedback,hHadamardStep,hRootsAt,hPrepareOnOffset,hFeedbackAt,hStepAt,hCommandAt,hContextAt,hSendAt,
      (fun view table i stage => hCCZAt i stage.val view table),hHadamardAt,hTerminalAt,hBoundsAt,hPublicCap,hRaw,hAbsent⟩
  have hHonestTarget : ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank state seed split tracks := by
    apply protocolTargetHonestContinuation_of_callbacks V beforeCCZ prior Pprep hReadContext hSeedAt hHadamardFeedback
      hHadamardStep hRootsAt hPrepareOnOffset split tracks hFeedbackAt hStepAt hCommandAt hContextAt hSendAt
      (fun view table i stage => hCCZAt i stage.val view table) hHadamardAt hTerminalAt M hFitsV
      (fun lam C => by rw [Prover.appendDisclosure_rounds]; exact hClock lam C) hBoundsAt hPublicCap hRaw hDecode
  refine ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,encodeSource,geometry,physicalBase,bank,state,family,
    readContext,seed,hStepModel,step,capacity,decode,M,alphabet,hFront,hPrior,hV,hPrep,hP,hVMsg.trans hMsg,hVCoin.trans hCoin,hFitsV,
    hFrontSpec,hAuth,hContinuations,hOutputWidth,hDecode,hComplete,?_,?_,?_,?_,hReadContext,hSeedAt,hPublicCap,?_⟩
  · intro lam C x
    obtain ⟨hRound,hLength,hP⟩ := hVSize lam C
    have hPriorRound : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
    refine ⟨hPriorRound,?_,hLength,hP⟩
    rw [hRound,hPriorRound,protocolThroughTargetRounds]
    omega
  · intro lam C tape tr x hi
    exact (hRuntime lam C tape tr).1 hi
  · intro lam C tape tr x hi
    have hPriorRound : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
    have hi' : tr.length < prior.rounds x := by omega
    exact ((hRuntime lam C tape tr).1 hi').trans (hBefore lam C tape tr hi)
  · intro lam C tape tr x view start accepted advance instructions current
    refine ⟨(hRuntime lam C tape tr).2.1,?_⟩
    intro hFit
    exact ((hRuntime lam C tape tr).2.2 hFit).2
  refine ⟨hadamard,ccz,terminal,bounds,hBoundsAt,hHadamardAt,hTerminalAt,?_,
    ⟨hadamardFeedback,hHadamardFeedback,hHadamardStep⟩,?_,hVMsg,hPreparationLayout,hPriorAccepted,hImpl,?_,hFourQuotient,hCCZQuotient,
    hFourActive,hCCZActive,hTargetCompact,hCompactAll,hTargetQuotient,hNativeSourceQuotient,hPostBell false,hPostBell true,
    hOriginalFour,hHonestTarget,hRuntimeSpec⟩
  · exact ⟨roots,offsetOf,prepare,feedback,command,send,context,hContextAt,hOffsetAt,hRootsAt,hPrepareAt,
      hFeedbackAt,hCommandAt,hStepAt,hSendAt,hCCZAt⟩
  · intro lam C tape tr x view start accepted advance instructions current hFit
    exact ((hRuntime lam C tape tr).2.2 hFit).1
  intro lam C
  let x := commonInput lam C
  have hPriorRound : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
  have hVAfter : prior.rounds x ≤ V.rounds x := by rw [(hVSize lam C).1]; exact Nat.le_add_right ..
  refine hContinuations.appendTargetCommands hFitsV lam C hPriorRound hVAfter hVMsg
    (fun tape tr h => (hRuntime lam C tape tr).1 h) (hPriorAccepted lam C) ?_
  intro tape tr cut hLen hStart hCut hAccept
  obtain ⟨cmd,hRead,hExact,_⟩ := hTargetCompact lam C tape tr cut hLen hStart hCut hAccept
  exact ⟨cmd,hRead,hExact⟩

end QSampVerif.HNTest.NativeMeasurement
