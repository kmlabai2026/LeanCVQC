import Theorems.Lem_QSampVerif_NativeSourceIdealWordAverage

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

/-- The normalized ideal retained state determined by the original
cipher, raw first report and twirl. -/
noncomputable abbrev nativeSourceIdealRecordedWord {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (r : SourceRecord S κ L first) (q : IdealTwirlCoins) (v : Qubits 9) (ψ : QState m) : QState (regularTagWidth m) :=
  let msg := (nativeSourceOriginalPacket S κ L first reference r).1
  let word := nativeIdealTwirlWord m q ++ reconstructionCircuit (retainedLabelLayout m) axes
  let firstKet := response (some first) msg ψ (show Outcome (some first) from r.2.2)
  let initial := retainedSignedDataChart m (sourceSignedDilation next anchor *ᵥ firstKet)
  retainedRecordedKet v (runLayered word initial) ∘ retainedLayoutBasis m

/-- The original fixed ideal branch has its genuine cipher and
twirl probability after any linear reserved response. -/
theorem nativeSourceIdealRecordedWord_dyad {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (twirl : IdealTwirlCoins)
    (v : Qubits 9) (B : QState (regularTagWidth n) →ₗ[ℂ] QState m) (ψ : QState n) :
    let original := (nativeCompleteSourceCall S κ L first next ⟨true,anchor,axes,reference,decode⟩).op (v,.inr (twirl,r)) *ᵥ ψ
    let recorded := nativeSourceIdealRecordedWord S κ L first next anchor axes reference r twirl v ψ
    Matrix.vecMulVec (B original) (star (B original)) =
      nativeSourceRetainedAdviceWeight S κ L (.inl false) • Matrix.vecMulVec (B recorded) (star (B recorded)) :=
  nativeSourceIdealRetainedWord_dyad S κ L first next anchor axes reference decode r twirl v B ψ

end QSampVerif.HNTest.NativeLabel
