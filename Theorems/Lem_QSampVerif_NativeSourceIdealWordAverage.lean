import Theorems.Lem_QSampVerif_NativeSourceIdealFixedCipher
import Theorems.Lem_QSampVerif_NativeSourceTapeFixedRetainedWord
import Theorems.Lem_QSampVerif_NativeSourceRetainedAdvice

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical
attribute [local irreducible] nativeMarkedSecondLinear nativeSourceRetainedWordKet nativeIdealTwirlWord
  nativeCompleteSourceCall retainedRecordedKet

/-- The original ideal twirl contributes the square of its native
amplitude, exactly the uniform probability of one chosen twirl. -/
theorem nativeSourceIdealTwirl_weight : (Fintype.card IdealTwirlCoins : ℝ)⁻¹ = (1/2 : ℝ)^19 := by
  have h : Fintype.card IdealTwirlCoins = 2^19 := by
    change Fintype.card (Bool × (Fin 18 → Bool)) = _
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    decide
  rw [h]
  norm_num

/-- The two independent original ideal probabilities also multiply
its full dyad after the reserved second response. -/
theorem nativeSourceIdealRetainedWord_dyad {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (twirl : IdealTwirlCoins)
    (v : Qubits 9) (B : QState (regularTagWidth n) →ₗ[ℂ] QState m) (ψ : QState n) :
    let msg := (nativeSourceOriginalPacket S κ L first reference r).1
    let word := nativeIdealTwirlWord n twirl ++ reconstructionCircuit (retainedLabelLayout n) axes
    let firstKet := response (some first) msg ψ (show Outcome (some first) from r.2.2)
    let initial := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ firstKet)
    let recorded := retainedRecordedKet v (runLayered word initial) ∘ retainedLayoutBasis n
    let original := (nativeCompleteSourceCall S κ L first next ⟨true,anchor,axes,reference,decode⟩).op (v,.inr (twirl,r)) *ᵥ ψ
    Matrix.vecMulVec (B original) (star (B original)) = nativeSourceRetainedAdviceWeight S κ L (.inl false) •
      Matrix.vecMulVec (B recorded) (star (B recorded)) := by
  dsimp only
  have h := nativeSourceIdealRecorded_fixedCipher S κ L first next anchor axes reference decode r twirl v ψ
  have hDyad := nativeSourceWeightedDyad_afterLinear ((1/2 : ℝ)^19) (nativeSourceCipherWeight S κ L)
    (by positivity) (by unfold nativeSourceCipherWeight; positivity) B _ _ h
  have hWeight : (1/2 : ℝ)^19 * nativeSourceCipherWeight S κ L = nativeSourceRetainedAdviceWeight S κ L (.inl false) := by
    rw [nativeSourceRetainedAdviceWeight,nativeSourceRetainedExtraWeight_ideal,nativeSourceIdealTwirl_weight]
    exact mul_comm _ _
  exact hDyad.trans (congrArg (fun w : ℝ => w • _) hWeight)

end QSampVerif.HNTest.NativeLabel
