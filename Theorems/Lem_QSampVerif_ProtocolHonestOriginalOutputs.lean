import Theorems.Lem_QSampVerif_ProtocolHonestForestOutput
import Theorems.Lem_QSampVerif_ProtocolHonestForestRuntime
import Theorems.Lem_QSampVerif_ProtocolCCZNativePair

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram RealCompilerLayout

attribute [local irreducible] protocolScale Fintype.equivFin

/-- Quantitative honest correctness of the original full verifier and
prover once the strict Section 10 continuation from each Four path is known. -/
theorem protocolHonestOriginal_outputs_eventually
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Pprep P : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hFour : ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hImpl : ProtocolHonestPreparationImplementation S family Pprep physicalBase)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
    (hPriorCap : V.msgBound = prior.msgBound)
    (hPriorClock : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C)
    (hPriorNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    {decode : Str → Str} (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (hNative : ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep D)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAccept : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (hActor : ∀ lam C, P lam C =
      appendSharedPipeline D.toTM2ComputableAux (Pprep lam C).appendDisclosure
        (sharedEvalBounds D (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
        (protocolThroughTargetRounds lam C))
    (η : ℕ → ℝ) (hη : ∀ μ, 0 ≤ η μ)
    (hSecurity : ∀ budget loss : ℝ, ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L, S.CorrectWithin (μ^b) L (Real.exp (budget*(μ : ℝ)^2)) (η μ)) ∧
      Real.exp (loss*(μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)))
    (hTail : ∀ lam C, C.Valid →
      ProtocolOriginalCCZHonestTail (V := V) (beforeCCZ := beforeCCZ) hFront physicalBase Pprep D lam C) :
    ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      let ε := 4*Real.exp (-(protocolScale lam C.encode.length : ℝ))
      outDist V (P lam C) lam C none ≤ ε ∧
        tvDist (outDist V (P lam C) lam C) (compiledTargetCircuit lam C).pushSome ≤ ε := by
  obtain ⟨sourceFn,tagFn,B,T,sourceAlphabet,tagAlphabet,hCompiler,hTag,hCircuit,hPrep,hBase⟩ := hImpl
  let _ := sourceAlphabet
  let _ := tagAlphabet
  have hCapBefore := hPriorCap.trans hCCZ.2.2.2.2.2
  apply protocolHonestPrepared_outputs_eventually hFront hFrontPPT hCap hCoin B T D hCircuit hCompiler hTag hPrep hBase
    hNative hNext hAccept hClock hActor η hη hSecurity
  intro lam C hC
  have hOrder : beforeCCZ.rounds (commonInput lam C) ≤ prior.rounds (commonInput lam C) := by
    rw [hCCZ.2.2.2.1 lam C,hPriorClock lam C,protocolThroughCCZRounds]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have hNextBefore (tape : Str) (tr : Transcript) (hLen : tr.length < beforeCCZ.rounds (commonInput lam C)) :
      let x := commonInput lam C
      V.next (V.view x tape tr) = beforeCCZ.next (beforeCCZ.view x tape tr) :=
    (hPriorNext lam C tape tr (hLen.trans_le hOrder)).trans (hCCZ.2.2.2.2.1 _ tape tr hLen)
  have hForest := protocolNativeHonestForestLaw_of_afterFour hFront hAuth hLayout hFour hCap hCapBefore
    D hDecode lam C hNextBefore (hTail lam C hC)
  exact protocolHonestPreparedSuffixSpec_of_forest hFront hCap B T D hCircuit hPrep hBase lam C hForest

end QSampVerif.HNTest.NativeMeasurement
