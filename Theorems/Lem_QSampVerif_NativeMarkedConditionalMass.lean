import Theorems.Lem_QSampVerif_NativeMarkedFamilySideMass
import Theorems.Lem_QSampVerif_RSPNativeUnretainedAttempt
import Theorems.Lem_QSampVerif_HNNativeConditionedEffects
import Theorems.Lem_QSampVerif_HNCompiledTrial

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeIndependentPrefixes
open scoped Matrix Classical

/-- The counted bad mass includes every result of reconstruction and
of the original second reply, including a bad outcome which triggers
abort. The fresh key and ciphertext probabilities occur in the initial
raw-record amplitude. -/
noncomputable def nativeMarkedBadMass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (selected : SourceRecord S κ L first → MarkedContinuationSetting) (message : SourceRecord S κ L first → Str)
    (input : QState n) : ℝ :=
  let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  ∑ r : SourceRecord S κ L first, ∑ label : Qubits 9, ∑ raw : Qubits next.outW.length,
    bornWeight (nativeMarkedRoundBranch next anchor (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
      true false (selected r) (message r) label raw
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r))

theorem nativeMarkedBadMass_eq_effect {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (selected : SourceRecord S κ L first → MarkedContinuationSetting) (message : SourceRecord S κ L first → Str)
    (input : QState n) :
    nativeMarkedBadMass S κ L first next anchor axes decode selected message input =
      sourceEffectValue (physicalSourceBadEffect S κ L first next decode anchor axes) input := by
  rw [physicalSourceBadEffect_value]
  unfold nativeMarkedBadMass physicalSourceFailure
  apply Finset.sum_congr rfl
  intro r _
  rw [nativeMarkedRoundBranch_bad_bornWeight, physicalBadAmplitude_bornWeight]
  rfl

/-- On the physical counter event, the loss effect is exactly the sum of
those counted-bad probabilities over the live spectator fibers. This
uses the entire incoming entangled payload and its unnormalized mass. -/
theorem conditionalMarkedBadMass_eq_effect {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hEvent : event ∉ Set.range payload) (ψ : QState d) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep k) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (selected : PayloadSpectators payload → SourceRecord S κ L first → MarkedContinuationSetting)
    (message : PayloadSpectators payload → SourceRecord S κ L first → Str) :
    conditionalEffect payload event ψ (physicalSourceBadEffect S κ L first next decode anchor axes) =
      (∑ t : PayloadSpectators payload, if t ⟨event,hEvent⟩ then
        nativeMarkedBadMass S κ L first next anchor axes decode (selected t) (message t)
          (fun a => ψ ((wireSubsetBasisEquiv payload).symm (a,t))) else 0) / eventProbability event ψ := by
  unfold conditionalEffect
  rw [Complex.div_ofReal_re,acceptedEffect_eq_fiberSum payload event hEvent]
  simp only [nativeMarkedBadMass_eq_effect]

/-- The recorded test win is the original decrypted first answer and
literal raw second answer check on the physical two-round response. -/
noncomputable def nativeMarkedTestWinMass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (decode : RSPFirstDecoder) (trial : Trial 9) (input : QState n) : ℝ :=
  ∑ p : NativeUnretainedAttemptRecord S κ L first second,
    let lab := compiledCHSHFirstLabel S κ L (Question.frameWidth 9) p.1 (trial.first.fixedCode (Question.frameWidth 9)) decode
    if trial.acceptsReport lab (List.ofFn p.2) then
      bornWeight ((nativeUnretainedAttempt S κ L first second (.test trial)).op p *ᵥ input) else 0

theorem nativeMarkedTestWinMass_eq_score {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (decode : RSPFirstDecoder) (trial : Trial 9) (hTrial : trial.first.jointSize ≤ 3)
    (input : QState n) :
    nativeMarkedTestWinMass S κ L first second decode trial input =
      (trial.questionSet (Question.frameWidth 9) decode).testScore S κ L first second input := by
  rw [fixedTrial_score_records]
  let q := trial.first.fixedCode (Question.frameWidth 9)
  let score (ℓ : ℕ) := ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
    selectedReportWeight second trial.second.code (trial.acceptsReport (decodedLabel S κ L ℓ r q decode))
      (compiledCHSHFirstState S κ L ℓ first q input r)
  change _ = score q.length
  have hWidth : q.length = Question.frameWidth 9 := sourceQuestion_frame_length trial.first hTrial
  rw [hWidth]
  change (∑ p : SourceRecord S κ L first × Qubits second.outW.length,
    if trial.acceptsReport (compiledCHSHFirstLabel S κ L (Question.frameWidth 9) p.1 q decode) (List.ofFn p.2) then
      bornWeight ((nativeUnretainedAttempt S κ L first second (.test trial)).op p *ᵥ input) else 0) = _
  rw [Fintype.sum_prod_type]
  unfold score
  apply Finset.sum_congr rfl
  intro r _
  unfold selectedReportWeight decodedLabel
  apply Finset.sum_congr rfl
  intro b _
  rw [nativeUnretainedAttempt_mulVec]
  rfl

/-- Uniform fresh test coins give the exact physical sampled win rate
under the same selected prefix event used for the counted-bad mass. -/
theorem conditionalMarkedTestWinMass_eq_effect {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hEvent : event ∉ Set.range payload) (ψ : QState d) (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep k) (decode : RSPFirstDecoder) :
    conditionalEffect payload event ψ (sampledSourceWinEffect S κ L bits first second decode) =
      (∑ t : PayloadSpectators payload, if t ⟨event,hEvent⟩ then ((2 : ℝ)^bits)⁻¹ * ∑ coin : Qubits bits,
        nativeMarkedTestWinMass S κ L first second decode (sourceTrial (sampleSourceCoins bits coin))
          (fun a => ψ ((wireSubsetBasisEquiv payload).symm (a,t))) else 0) / eventProbability event ψ := by
  unfold conditionalEffect
  rw [Complex.div_ofReal_re,acceptedEffect_eq_fiberSum payload event hEvent]
  have hFit (coin : Qubits bits) : (sourceTrial (sampleSourceCoins bits coin)).first.jointSize ≤ 3 :=
    (cliffordTrial_withinFrame (sampleSourceCoins bits coin)).1
  simp only [sampledSourceWinEffect_value,sampledCliffordScore,nativeMarkedTestWinMass_eq_score _ _ _ _ _ _ _ (hFit _)]

end QSampVerif.HNTest.NativeLabel
