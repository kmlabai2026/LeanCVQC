import Theorems.Lem_QSampVerif_NativeSourceIdealWordAverage
import Theorems.Lem_QSampVerif_NativeSourceSelectedPhaseAverage
import Theorems.Lem_QSampVerif_NativeSourcePreparationLabelPaths

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeMarkedSecondLinear nativeCompleteSourceCall retainedRecordedKet nativeIdealTwirlWord
  nativeSourceRetainedWordKet nativeSourceSelectedFirstKet

theorem nativeSourceIdealFirst_eq_selected {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (twirl : IdealTwirlCoins) (v : Qubits 9) (ψ : QState m) :
    let word := nativeIdealTwirlWord m twirl ++ reconstructionCircuit (retainedLabelLayout m) axes
    (nativeCompleteSourceCall S κ L first next ⟨true,anchor,axes,reference,decode⟩).op (v,.inr (twirl,r)) *ᵥ ψ =
      (Real.sqrt ((1/2 : ℝ)^19) : ℂ) • nativeSourceSelectedFirstKet S κ L first next anchor reference word r v ψ := by
  intro word
  let msg := (nativeSourceOriginalPacket S κ L first reference r).1
  let c : ℂ := Real.sqrt (nativeSourceCipherWeight S κ L)
  let t : ℂ := Real.sqrt ((1/2 : ℝ)^19)
  let prepared := nativeSourceRetainedWordPreparedKet first next msg anchor word ψ r.2.2 v
  have hIdeal : (nativeCompleteSourceCall S κ L first next ⟨true,anchor,axes,reference,decode⟩).op (v,.inr (twirl,r)) *ᵥ ψ =
      t • c • prepared := by
    simpa only [prepared,nativeSourceRetainedWordPreparedKet,c,t] using
      nativeSourceIdealRecorded_fixedCipher S κ L first next anchor axes reference decode r twirl v ψ
  have hSelected : nativeSourceSelectedFirstKet S κ L first next anchor reference word r v ψ = c • prepared :=
    nativeSourceSelectedFirstKet_fixedCipher S κ L first next anchor reference word r v ψ
  exact hIdeal.trans (congrArg (fun φ : QState (regularTagWidth m) => t • φ) hSelected.symm)

/-- The original branch family carries the twirl amplitude before the
actual reserved reply and the native labelled readout. -/
theorem nativeSourceIdealFirstBranch_scaled {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (twirl : IdealTwirlCoins) (v : Qubits 9) (ψ : QState m) :
    let c : NativeSourceChoice := ⟨true,anchor,axes,reference,decode⟩
    let word := nativeIdealTwirlWord m twirl ++ reconstructionCircuit (retainedLabelLayout m) axes
    (nativeSourcePreparationBranches S κ L first next c ψ).state (v,.inr (twirl,r)) =
      (Real.sqrt ((1/2 : ℝ)^19) : ℂ) • nativeSourceSelectedFirstKet S κ L first next anchor reference word r v ψ := by
  intro c word
  unfold nativeSourcePreparationBranches
  exact nativeSourceIdealFirst_eq_selected S κ L first next anchor axes reference decode r twirl v ψ

/-- The exact native ideal twirl adds its own probability to the selected
reference-question branch before any reserved linear reply. -/
theorem nativeSourceIdealBefore_twirlDyad {m result : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first)
    (twirl : IdealTwirlCoins) (v : Qubits 9) (ψ : QState m) (B : QState (regularTagWidth m) →ₗ[ℂ] QState result) :
    let word := nativeIdealTwirlWord m twirl ++ reconstructionCircuit (retainedLabelLayout m) axes
    let φ := (nativeCompleteSourceCall S κ L first next ⟨true,anchor,axes,reference,decode⟩).op (v,.inr (twirl,r)) *ᵥ ψ
    let η := nativeSourceSelectedFirstKet S κ L first next anchor reference word r v ψ
    Matrix.vecMulVec (B φ) (star (B φ)) = (1/2 : ℝ)^19 • Matrix.vecMulVec (B η) (star (B η)) := by
  intro word φ η
  let w := (1/2 : ℝ)^19
  have hBefore : φ = (Real.sqrt w : ℂ) • (Real.sqrt 1 : ℂ) • η := by
    simpa only [Real.sqrt_one,Complex.ofReal_one,one_smul] using
      nativeSourceIdealFirst_eq_selected S κ L first next anchor axes reference decode r twirl v ψ
  simpa only [mul_one] using nativeSourceWeightedDyad_afterLinear w 1 (by positivity) zero_le_one B φ η hBefore

theorem nativeSourceIdealWeights (S : QFHEScheme) (κ L : ℕ) :
    (1/2 : ℝ)^19 * nativeSourceCipherWeight S κ L = nativeSourceRetainedAdviceWeight S κ L (.inl false) := by
  rw [nativeSourceRetainedAdviceWeight,nativeSourceRetainedExtraWeight_ideal,nativeSourceIdealTwirl_weight]
  exact mul_comm _ _

end QSampVerif.HNTest.NativeLabel
