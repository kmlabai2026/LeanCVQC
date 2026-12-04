import Theorems.Lem_QSampVerif_NativeSourceIdealRawWindow

set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeCompleteSourceCall nativeMarkedSecondLinear

private theorem sourceRawOperator_mulVec {n m : ℕ} (B : QState m →ₗ[ℂ] QState m)
    (A : Matrix (Qubits m) (Qubits n) ℂ) (before : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    (B.toMatrix' * A * before) *ᵥ ψ = B.toMatrix' *ᵥ (A *ᵥ (before *ᵥ ψ)) := by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]

/-- The original fixed ideal raw operator acts on the exact incoming
before-state, followed by its unchanged reserved response operator. -/
theorem nativeSourceIdealFixedRawCall_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (r : SourceRecord S κ L first) (label : Qubits 9) (raw : Qubits next.outW.length)
    (before : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) (q : IdealTwirlCoins) :
    let original := nativeSourceIdealFixedRawCall S κ L first next choose hIdeal label r before raw
    let after := nativeMarkedSecondLinear next choose.anchor [] raw
    let A := (nativeCompleteSourceCall S κ L first next choose).op (label,.inr (q,r))
    original.original q *ᵥ ψ = after.toMatrix' *ᵥ (A *ᵥ (before *ᵥ ψ)) := by
  intro original after A
  have hOp : original.original q = after.toMatrix' * A * before := rfl
  exact (congrArg (fun M => M *ᵥ ψ) hOp).trans (sourceRawOperator_mulVec after A before ψ)

end QSampVerif.HNTest.NativeLabel
