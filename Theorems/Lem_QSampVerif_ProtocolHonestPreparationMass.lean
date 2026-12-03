import Theorems.Lem_QSampVerif_ProtocolPreparationDecay
import Theorems.Lem_QSampVerif_NativeSharedPreparationPrefix
import Theorems.Lem_QSampVerif_ProtocolFourDistillationSizes

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram Turing

noncomputable section

/-- Evaluate the preparation decision on the actual full prover using
the final verifier's messages and coins up to that round boundary. -/
def protocolHonestPreparationMass (V front : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) : ℝ :=
  let x := commonInput lam C
  rspFairAverage (fun seed : Qubits (V.coinLen x) =>
    let tape := List.ofFn seed
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let decide := fun tr => front.output (front.view x tape tr)
    runParty (adaptiveParty next decide) P (front.rounds x) (some []))

/-- The original source and MBQC bound transfers exactly to the
preparation rounds of the full native honest prover. -/
theorem protocolHonestPreparationMass_le_loss {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V : ClassicalVerifier} {Pprep P : ℕ → TargetCircuit → Prover}
    (tailRounds : ℕ → TargetCircuit → ℕ) (lam : ℕ) (C : TargetCircuit) (ε : ℝ)
    (hPrep : ProtocolPreparationCompleteBound front Pprep lam C ε)
    (hP : P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
      (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl (tailRounds lam C))
    (hMsg : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
    (hNext : ∀ tape (tr : Transcript), let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) :
    1-protocolPreparationError lam C ε ≤ protocolHonestPreparationMass V front (P lam C) lam C := by
  let x := commonInput lam C
  let p := Pprep lam C
  let d := sharedEvalBounds M p.n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
  obtain ⟨hRounds,hAcceptance⟩ := hPrep
  unfold protocolHonestPreparationMass
  rw [hP,hCoin]
  have hSame (seed : Qubits (front.coinLen x)) :
      let tape := List.ofFn seed
      let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
      let decide := fun tr => front.output (front.view x tape tr)
      runParty (adaptiveParty next decide) (appendSharedPipeline M.toTM2ComputableAux p.appendDisclosure d rfl (tailRounds lam C))
        (front.rounds x) (some []) = runParty (front.party x tape) p (front.rounds x) (some []) :=
    runParty_appendSharedPipeline_originalFront M.toTM2ComputableAux p d rfl (tailRounds lam C) front V x (List.ofFn seed)
      hRounds.symm (congrFun hMsg x) (hNext (List.ofFn seed)) (some [])
  change 1-protocolPreparationError lam C ε ≤ rspFairAverage (fun seed : Qubits (front.coinLen x) =>
    runParty (adaptiveParty (fun tr => (V.next (V.view x (List.ofFn seed) tr)).take (V.msgBound x))
      (fun tr => front.output (front.view x (List.ofFn seed) tr)))
      (appendSharedPipeline M.toTM2ComputableAux p.appendDisclosure d rfl (tailRounds lam C)) (front.rounds x) (some []))
  simpa only [hSame] using hAcceptance

/-- The actual full native honest prover passes the original
preparation decision with exponentially high probability. -/
theorem protocolHonestPreparationMass_eventually {S : QFHEScheme} {b : ℕ} (η : ℕ → ℝ)
    (hη : ∀ μ, 0 ≤ η μ)
    (hSecurity : ∀ budget loss : ℝ, ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L, S.CorrectWithin (μ^b) L (Real.exp (budget*(μ : ℝ)^2)) (η μ)) ∧
      Real.exp (loss*(μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)))
    {front V : ClassicalVerifier} {Pprep P : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFrontPPT : front.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (tailRounds : ℕ → TargetCircuit → ℕ)
    (hPrep : ∀ lam C (ε : ℝ), 0 ≤ ε →
      S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
      ProtocolPreparationCompleteBound front Pprep lam C ε)
    (hP : ∀ lam C, P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
      (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl (tailRounds lam C))
    (hMsg : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
    (hNext : ∀ lam C tape (tr : Transcript), let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) :
    ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam →
      1-4*Real.exp (-(protocolScale lam C.encode.length : ℝ)) ≤ protocolHonestPreparationMass V front (P lam C) lam C := by
  obtain ⟨lam₀,h⟩ := protocolPreparationError_eventually_le η hη hSecurity hFrontPPT hFront
  refine ⟨lam₀,fun lam C hLam => ?_⟩
  let μ := protocolScale lam C.encode.length
  obtain ⟨hCorrect,hLoss⟩ := h lam C hLam
  exact (sub_le_sub_left hLoss 1).trans (protocolHonestPreparationMass_le_loss M tailRounds lam C (η μ)
    (hPrep lam C (η μ) (hη μ) hCorrect) (hP lam C) hMsg hCoin (hNext lam C))

end

end QSampVerif.HNTest.NativeMeasurement
