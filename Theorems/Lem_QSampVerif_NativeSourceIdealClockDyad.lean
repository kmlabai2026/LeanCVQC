import Theorems.Lem_QSampVerif_NativeSourceIdealWordAverage
import Theorems.Lem_QSampVerif_NativeSourcePreparationLabelPaths
import Theorems.Lem_QSampVerif_NativeSourceIdealRawWindow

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

private theorem sourceIdealSecondMatrix {n m : ℕ} (B : QState n →ₗ[ℂ] QState m) (x y : QState n) (w : ℝ)
    (h : Matrix.vecMulVec (B x) (star (B x)) = w • Matrix.vecMulVec (B y) (star (B y))) :
    Matrix.vecMulVec (B.toMatrix' *ᵥ x) (star (B.toMatrix' *ᵥ x)) =
      w • Matrix.vecMulVec (B.toMatrix' *ᵥ y) (star (B.toMatrix' *ᵥ y)) := by
  simp only [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',h]

/-- The actual reserved response matrix carries the normalized
ideal probabilities on the original fixed raw report. -/
theorem nativeSourceIdealRecordedWord_dyad_matrix {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (twirl : IdealTwirlCoins)
    (v : Qubits 9) (B : QState (regularTagWidth n) →ₗ[ℂ] QState m) (ψ : QState n) :
    let original := (nativeCompleteSourceCall S κ L first next ⟨true,anchor,axes,reference,decode⟩).op (v,.inr (twirl,r)) *ᵥ ψ
    let recorded := nativeSourceIdealRecordedWord S κ L first next anchor axes reference r twirl v ψ
    Matrix.vecMulVec (B.toMatrix' *ᵥ original) (star (B.toMatrix' *ᵥ original)) =
      nativeSourceRetainedAdviceWeight S κ L (.inl false) • Matrix.vecMulVec (B.toMatrix' *ᵥ recorded) (star (B.toMatrix' *ᵥ recorded)) :=
  sourceIdealSecondMatrix B _ _ _ (nativeSourceIdealRecordedWord_dyad S κ L first next anchor axes reference decode r twirl v B ψ)

/-- Use the original full retained choice without unfolding the source
call while matching the two independent weights. -/
theorem nativeSourceIdealRecordedWord_dyad_matrix_of_choice {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (r : SourceRecord S κ L first) (twirl : IdealTwirlCoins) (v : Qubits 9)
    (B : QState (regularTagWidth n) →ₗ[ℂ] QState m) (ψ : QState n) :
    let original := (nativeCompleteSourceCall S κ L first next choose).op (v,.inr (twirl,r)) *ᵥ ψ
    let recorded := nativeSourceIdealRecordedWord S κ L first next choose.anchor choose.axes choose.reference r twirl v ψ
    Matrix.vecMulVec (B.toMatrix' *ᵥ original) (star (B.toMatrix' *ᵥ original)) =
      nativeSourceRetainedAdviceWeight S κ L (.inl false) • Matrix.vecMulVec (B.toMatrix' *ᵥ recorded) (star (B.toMatrix' *ᵥ recorded)) := by
  rcases choose with ⟨ideal,anchor,axes,reference,decode⟩
  cases ideal
  · contradiction
  · exact nativeSourceIdealRecordedWord_dyad_matrix S κ L first next anchor axes reference decode r twirl v B ψ

/-- The real-branch summand is exactly zero in the original ideal
instrument. -/
theorem nativeSourceIdealPreparation_realState_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (hIdeal : c.ideal = true)
    (ψ : QState n) (v : Qubits 9) (r : SourceRecord S κ L first) :
    (nativeSourcePreparationBranches S κ L first next c ψ).state (v,.inl r) = 0 := by
  change (nativeCompleteSourceCall S κ L first next c).op (v,.inl r) *ᵥ ψ = 0
  rw [nativeSourceIdealOp_real_zero S κ L first next c hIdeal v r,Matrix.zero_mulVec]

/-- Read a fixed ideal original branch directly in the reserved
instrument, with its exact normalized word and coin weight. -/
theorem nativeSourceIdealPreparation_wordDyad {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (twirl : IdealTwirlCoins)
    (v : Qubits 9) (B : QState (regularTagWidth n) →ₗ[ℂ] QState m) (ψ : QState n) :
    let c : NativeSourceChoice := ⟨true,anchor,axes,reference,decode⟩
    let original := (nativeSourcePreparationBranches S κ L first next c ψ).state (v,.inr (twirl,r))
    let recorded := nativeSourceIdealRecordedWord S κ L first next anchor axes reference r twirl v ψ
    Matrix.vecMulVec (B original) (star (B original)) =
      nativeSourceRetainedAdviceWeight S κ L (.inl false) • Matrix.vecMulVec (B recorded) (star (B recorded)) :=
  nativeSourceIdealRecordedWord_dyad S κ L first next anchor axes reference decode r twirl v B ψ

end QSampVerif.HNTest.NativeLabel
