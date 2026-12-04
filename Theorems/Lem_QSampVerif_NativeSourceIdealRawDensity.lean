import Theorems.Lem_QSampVerif_NativeSourceIdealRawOperator
import Theorems.Lem_QSampVerif_NativeSourceIdealClockDyad

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeSourceOriginalPacket nativeCompleteSourceCall nativeMarkedSecondLinear

/-- On each exact original raw record the ideal Kraus branch carries
its genuine cipher and twirl probabilities. -/
theorem nativeSourceIdealFixedRawCall_cipherTwirlDyad {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (r : SourceRecord S κ L first) (label : Qubits 9) (v : Qubits next.outW.length)
    (before : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) (q : IdealTwirlCoins) :
    let call := nativeSourceIdealFixedRawCall S κ L first next choose hIdeal label r before v
    let φ := (nativeMarkedSecondLinear next choose.anchor [] v).toMatrix' *ᵥ
      (nativeSourceIdealRecordedWord S κ L first next choose.anchor choose.axes choose.reference r q label (before *ᵥ ψ))
    call.original q * Matrix.vecMulVec ψ (star ψ) * (call.original q)ᴴ =
      nativeSourceRetainedAdviceWeight S κ L (.inl false) • Matrix.vecMulVec φ (star φ) := by
  intro call φ
  have hOriginal := nativeSourceIdealFixedRawCall_dyadPost S κ L first next choose hIdeal r label v before ψ q
  have hNormalized := nativeSourceIdealRecordedWord_dyad_matrix_of_choice S κ L first next choose hIdeal r q label
    (nativeMarkedSecondLinear next choose.anchor [] v) (before *ᵥ ψ)
  exact hOriginal.trans hNormalized

/-- Sum the original weighted ideal branches on an unchanged complete
raw report. -/
theorem nativeSourceIdealFixedRawCall_cipherTwirlDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (r : SourceRecord S κ L first) (label : Qubits 9) (v : Qubits next.outW.length)
    (before : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    let call := nativeSourceIdealFixedRawCall S κ L first next choose hIdeal label r before v
    krausApply call.original (Matrix.vecMulVec ψ (star ψ)) =
      ∑ q : IdealTwirlCoins, nativeSourceRetainedAdviceWeight S κ L (.inl false) •
        let φ := (nativeMarkedSecondLinear next choose.anchor [] v).toMatrix' *ᵥ
          (nativeSourceIdealRecordedWord S κ L first next choose.anchor choose.axes choose.reference r q label (before *ᵥ ψ))
        Matrix.vecMulVec φ (star φ) := by
  intro call
  unfold krausApply
  exact Finset.sum_congr rfl (fun q _ =>
    nativeSourceIdealFixedRawCall_cipherTwirlDyad S κ L first next choose hIdeal r label v before ψ q)

end QSampVerif.HNTest.NativeLabel
