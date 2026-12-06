import Theorems.Lem_QSampVerif_ProtocolNativeTargetPair
import Theorems.Lem_QSampVerif_ProtocolPreparedFinishPlaced

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram NativeRoundSerializer NativeFixedTranscript
open NativeProgramEncoding
open scoped Matrix

/-- The complete target actor admits the physical event formula on the same
honest prover that runs the original preparation. Its actual source,
retained state, and terminal width are available together with that formula. -/
theorem protocolNativeTargetPhysicalPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ (front beforeCCZ prior V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str)
      (family : ℕ → TargetCircuit → PublicSource) (decode : Str → Str)
      (M : TM2ComputableInPolyTime (id : Str → Str) id decode) (alphabet : ∀ k, Fintype (M.tm.Γ k)),
      letI := alphabet
      front.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧ ProtocolSharedEvalFits V Pprep ∧
      ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank ∧
      ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks ∧
      ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank ∧
      ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained ∧
      ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase ∧
      ProtocolHonestPreparationImplementation S family Pprep physicalBase ∧
      (∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
        sample.length = (targetTerminalWires lam C).length) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) ∧
      (∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
        S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
        ProtocolPreparationCompleteBound front Pprep lam C ε) ∧
      (∀ lam C, let x := commonInput lam C
        let prep := Pprep lam C
        let gates := protocolFourGateSlots lam C
        let reports := protocolFourReportSlots lam C
        let rounds := protocolThroughTargetRounds lam C
        let base := (physicalBase x).length
        let width (tape : Str) := mbqcPlanVertices (protocolRosterPlansFromTape lam C (offset x).length tape)
        let bounds := sharedEvalBounds M prep.n gates reports
        let honest := appendSharedPipeline M.toTM2ComputableAux prep.appendDisclosure bounds rfl rounds
        prep.steps.length = front.rounds x ∧
        V.rounds x = front.rounds x+1+rounds ∧
        P lam C = honest ∧
        ∃ fit : ∀ tape, base+width tape ≤ prep.n, ∀ event : Finset Str,
          SharedEvalEventPathLaw M prep.appendDisclosure gates reports rounds V lam C event ∧
          SharedEvalReducedEventPathLaw M prep.appendDisclosure gates reports rounds V lam C event width
            (fun tape => wireOffset base (fit tape)) ∧
          ∀ (tape : Str) (history : Transcript), history.length = prep.appendDisclosure.steps.length →
            let place := wireOffset base (fit tape)
            let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
            let accept := fun tr => acceptedEvent (V.output (V.view x tape tr)) event
            ∃ E : Matrix (Qubits (width tape)) (Qubits (width tape)) ℂ, IndependentEnsembleHybrid.IsEffect E ∧
              ∀ ψ : QState prep.n,
                runFrom (party next accept) honest (some [true]) prep.appendDisclosure.steps.length rounds history
                  (appendZeroState ψ (rounds*(bounds.width M.toTM2ComputableAux-prep.n))) =
                  (E * referenceMarginal place (Matrix.vecMulVec ψ (star ψ))).trace.re) ∧
      ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained ∧
      ProtocolNativeSourceSuffixCallbacks S b V suffix offset family ∧
      ProtocolNativeSourceProjectedCallbacks S b V suffix offset family ∧
      ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family ∧
      ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep M ∧
      ProtocolPostBellSuffixCallbacks S b V suffix offset family ∧
      ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true ∧
      ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank ∧
      (∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) ∧
      (∀ lam C, let x := commonInput lam C
        prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C) ∧
      ∃ context seed : Str → Str, TargetFrontContextSpec prior.rounds bank context ∧
        TargetInitialFromViewSpec context seed ∧
        ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks ∧
        V.msgBound = prior.msgBound ∧
        (∀ lam C tape tr, let x := commonInput lam C
          tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr)) ∧
        ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks ∧
        ProtocolNativeSourceDecodedCallbacks S b V suffix offset family := by
  obtain ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,source,geometry,physicalBase,bank,retained,family,
    context,seed,_,_,_,decode,M,alphabet,hFront,_,hV,hPrep,hP,hMsg,hCoin,hFits,hFrontSpec,hAuth,hTransitions,hWidth,hDecoder,
    hComplete,hActors,hNextPrior,hNext,_,hContext,hSeed,_,hTargets⟩ := protocolNativeTargetPair hS b split tracks
  let _ := alphabet
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hPriorMsg,hLayout,hAcceptPrior,hImpl,hCommands,hFourQuotient,hCCZQuotient,_,_,_,hCompact,
    hTargetQuotient,hSourceQuotient,hPostBell,hReplyOnlyPostBell,hOriginalFour,hHonestTarget,hRuntimeSpec⟩ := hTargets
  have hLabels : ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family :=
    protocolPreparedLabelSuffixCallbacks_of_pair hFrontSpec hAuth hLayout hTransitions hFourQuotient hCCZQuotient
      hTargetQuotient hPriorMsg hMsg (fun lam C => ⟨(hActors lam C).1,(hActors lam C).2.1⟩) hNextPrior hAcceptPrior
  have hProjected : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family :=
    protocolNativeSource_projected_callbacks hFrontSpec hAuth hLayout hTransitions hFourQuotient hCCZQuotient
      hTargetQuotient hPriorMsg hMsg (fun lam C => ⟨(hActors lam C).1,(hActors lam C).2.1⟩)
      hNextPrior hNext hAcceptPrior
  have hDecoded : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family :=
    protocolNativeSource_decoded_callbacks hFrontSpec hAuth hLayout hTransitions hFourQuotient hCCZQuotient
      hTargetQuotient hPriorMsg hMsg (fun lam C => ⟨(hActors lam C).1,(hActors lam C).2.1⟩)
      hNextPrior hNext hAcceptPrior
  have hPrepLength (lam : ℕ) (C : TargetCircuit) : (Pprep lam C).steps.length = front.rounds (commonInput lam C) := by
    obtain ⟨_,hClock,hLen,hActor⟩ := hActors lam C
    rw [hActor,appendSharedPipeline_rounds,Prover.appendDisclosure_rounds] at hLen
    omega
  have hFinish := protocolNativePreparedFinishSpec_of_compact hFrontSpec hLabels M hPrepLength
    (fun lam C => (hActors lam C).2.1) hCompact hDecoder
  have hAcceptFront (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
      let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true := by
    intro x hPass
    have hLive := hAcceptPrior lam C tape tr hPass
    cases hFrontOut : front.output (front.view x tape (tr.take (front.rounds x))) with
    | some a => rfl
    | none =>
      have hOrder : front.rounds x ≤ prior.rounds x := by
        have hClock : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hActors lam C).1
        omega
      have hFail := hTransitions.1 lam C tape (tr.take (prior.rounds x)) (by
        rw [List.take_take,Nat.min_eq_left hOrder]
        exact hFrontOut)
      change (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true at hLive
      rw [hFail] at hLive
      contradiction
  refine ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,source,geometry,physicalBase,bank,retained,family,
    decode,M,alphabet,hFront,hV,hPrep,hP,hMsg,hCoin,hFits,hFrontSpec,hAuth,hTransitions,hFourQuotient,hCCZQuotient,
    hLayout,hImpl,hWidth,hNext,hComplete,?_,hTargetQuotient,hSourceQuotient,hProjected,hLabels,hFinish,hPostBell,hReplyOnlyPostBell,
    hOriginalFour,hDecoder,hAcceptFront,hAcceptPrior,(fun lam C => (hActors lam C).1),context,seed,
    hContext,hSeed,hHonestTarget,hPriorMsg,hNextPrior,hRuntimeSpec,hDecoded⟩
  intro lam C x prep gates reports rounds base width bounds honest
  obtain ⟨_,hClock,_,hActor⟩ := hActors lam C
  change V.rounds x = front.rounds x+1+rounds at hClock
  have hPrepLen : prep.steps.length = front.rounds x := hPrepLength lam C
  have hStart : prep.appendDisclosure.steps.length = front.rounds x+1 := by
    rw [Prover.appendDisclosure_rounds,hPrepLen]
  have hRounds : V.rounds x = prep.appendDisclosure.steps.length+rounds := by rw [hStart,hClock]
  have hSpec : ProtocolEvalCommandSpec V lam C prep.appendDisclosure.steps.length prep.n gates reports := by
    rw [hStart]
    exact hCommands lam C
  have hFit (tape : Str) : base+width tape ≤ prep.n := (hLayout lam C).2.2 tape
  let place (tape : Str) := wireOffset base (hFit tape)
  have hCompactSpec : ProtocolEvalCommandSpecWith V lam C prep.appendDisclosure.steps.length prep.n gates reports
      (fun tape _ _ cmd => cmd.PlacedOn (place tape)) := by
    intro tape tr k _ hLen hFirst hEnd hPass
    rw [hStart] at hFirst
    obtain ⟨cmd,hRead,hSend,_,hPlaced⟩ := hCompact lam C tape tr k hLen hFirst hEnd hPass
    exact ⟨cmd,hRead,hSend,hPlaced⟩
  refine ⟨hPrepLen,hClock,hActor,hFit,?_⟩
  intro event
  refine ⟨outDist_event_eq_sharedEvalCoreReplyWords M prep.appendDisclosure gates reports rounds V lam C event hRounds hSpec hDecoder,?_,?_⟩
  · exact outDist_event_eq_sharedEvalReducedPaths M prep.appendDisclosure gates reports rounds V lam C event width place
      (outDist_event_eq_sharedEvalCoreReplyWords_with M prep.appendDisclosure gates reports rounds V lam C event hRounds _ hCompactSpec hDecoder)
  · intro tape history hHistory
    apply sharedEvalVerifier_continuationEffect M prep.appendDisclosure gates reports rounds (place tape) V lam C tape event history
      hHistory hRounds _ hDecoder
    intro other tr k _ hLen hFirst hEnd hPass
    obtain ⟨cmd,hRead,hSend,hPlaced⟩ := hCompactSpec other tr k hLen hFirst hEnd hPass
    exact ⟨cmd,hRead,hSend,fun h => h ▸ hPlaced⟩

end QSampVerif.HNTest.NativeMeasurement
