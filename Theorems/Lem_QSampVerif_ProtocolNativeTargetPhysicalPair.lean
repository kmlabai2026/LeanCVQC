import Theorems.Lem_QSampVerif_ProtocolNativeTargetPair
import Theorems.Lem_QSampVerif_NativeSharedHonestEvents

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram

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
      ∀ lam C, let x := commonInput lam C
        let prep := Pprep lam C
        let gates := protocolFourGateSlots lam C
        let reports := protocolFourReportSlots lam C
        let rounds := protocolThroughTargetRounds lam C
        prep.steps.length = front.rounds x ∧
        V.rounds x = front.rounds x+1+rounds ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux prep.appendDisclosure
          (sharedEvalBounds M prep.n gates reports) rfl rounds ∧
        ∀ event : Finset Str, SharedEvalEventPathLaw M prep.appendDisclosure gates reports rounds V lam C event := by
  obtain ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,source,geometry,physicalBase,bank,retained,family,
    _,_,_,_,_,decode,M,alphabet,hFront,_,hV,hPrep,hP,hMsg,hCoin,hFits,hFrontSpec,hAuth,hTransitions,hWidth,hDecoder,
    hComplete,hActors,_,hNext,_,_,_,_,hTargets⟩ := protocolNativeTargetPair hS b split tracks
  let _ := alphabet
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hLayout,_,hImpl,hCommands,hFourQuotient,hCCZQuotient⟩ := hTargets
  refine ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,source,geometry,physicalBase,bank,retained,family,
    decode,M,alphabet,hFront,hV,hPrep,hP,hMsg,hCoin,hFits,hFrontSpec,hAuth,hTransitions,hFourQuotient,hCCZQuotient,
    hLayout,hImpl,hWidth,hNext,hComplete,?_⟩
  intro lam C x prep gates reports rounds
  obtain ⟨_,hClock,hLen,hActor⟩ := hActors lam C
  change V.rounds x = front.rounds x+1+rounds at hClock
  change (P lam C).steps.length = V.rounds x at hLen
  have hPrepLen : prep.steps.length = front.rounds x := by
    rw [hActor,appendSharedPipeline_rounds,Prover.appendDisclosure_rounds] at hLen
    change prep.steps.length+1+rounds = V.rounds x at hLen
    omega
  have hStart : prep.appendDisclosure.steps.length = front.rounds x+1 := by
    rw [Prover.appendDisclosure_rounds,hPrepLen]
  have hRounds : V.rounds x = prep.appendDisclosure.steps.length+rounds := by rw [hStart,hClock]
  have hSpec : ProtocolEvalCommandSpec V lam C prep.appendDisclosure.steps.length prep.n gates reports := by
    rw [hStart]
    exact hCommands lam C
  refine ⟨hPrepLen,hClock,hActor,?_⟩
  intro event
  exact outDist_event_eq_sharedEvalCoreReplyWords M prep.appendDisclosure gates reports rounds V lam C event hRounds hSpec hDecoder

end QSampVerif.HNTest.NativeMeasurement
