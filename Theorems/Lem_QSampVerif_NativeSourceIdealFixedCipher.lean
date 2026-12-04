import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage
import Theorems.Lem_QSampVerif_NativeSourceIdealRecorded

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 3600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeIdealTwirlWord reconstructionCircuit nativeMarkedSecondLinear sourceSignedDilation retainedSignedDataChart

/-- The native ideal first response retains the exact independent
opaque packet and fixed native twirl weights on the recorded chart. -/
theorem nativeSourceIdealRecorded_fixedCipher {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (coins : IdealTwirlCoins) (v : Qubits 9) (ψ : QState n) :
    let msg := (nativeSourceOriginalPacket S κ L first reference r).1
    let word := nativeIdealTwirlWord n coins ++ reconstructionCircuit (retainedLabelLayout n) axes
    let firstKet := response (some first) msg ψ (show Outcome (some first) from r.2.2)
    let initial := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ firstKet)
    let recorded := retainedRecordedKet v (runLayered word initial) ∘ retainedLayoutBasis n
    (nativeCompleteSourceCall S κ L first next ⟨true,anchor,axes,reference,decode⟩).op (v,.inr (coins,r)) *ᵥ ψ =
      (Real.sqrt ((1/2 : ℝ)^19) : ℂ) • (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ) • recorded := by
  intro msg word firstKet initial chart
  let c := nativeSourceCipherWeight S κ L
  let t := (1/2 : ℝ)^19
  let unweighted := response (some first) msg ψ (show Outcome (some first) from r.2.2)
  let recorded := retainedRecordedKet v (runLayered word initial)
  let α := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (reference.fixedCode (Question.frameWidth 9)) ψ r
  have hCipher : α = (Real.sqrt c : ℂ) • unweighted := by
    rcases r with ⟨g,e,u⟩
    rfl
  have hRecord : retainedRecordedKet v (runLayered word (retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ α))) =
      (Real.sqrt c : ℂ) • recorded := by
    rw [hCipher,Matrix.mulVec_smul,map_smul,Steane.runLayered_smul]
    funext x
    simp only [retainedRecordedKet,Pi.smul_apply,smul_eq_mul,recorded]
    split <;> first | rfl | simp only [mul_zero]
  let M := nativeIdealBranchOperator S κ L first next anchor axes reference v (coins,r)
  change M.submatrix (retainedLayoutBasis n) id *ᵥ ψ = _
  have hReindex : M.submatrix (retainedLayoutBasis n) id *ᵥ ψ = (M *ᵥ ψ) ∘ retainedLayoutBasis n := by
    funext x
    rfl
  rw [hReindex]
  have h := nativeIdealBranchOperator_recorded_mulVec S κ L first next anchor axes reference r coins v ψ
  change M *ᵥ ψ = _ at h
  rw [h,hRecord]
  rfl

/-- The reserved response carries both independent native coin
probabilities into the ket density through its linear action. -/
theorem nativeSourceWeightedDyad_afterLinear {n m : ℕ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (B : QState n →ₗ[ℂ] QState m) (x y : QState n)
    (h : x = (Real.sqrt a : ℂ) • (Real.sqrt b : ℂ) • y) :
    Matrix.vecMulVec (B x) (star (B x)) = (a*b) • Matrix.vecMulVec (B y) (star (B y)) := by
  rw [h,map_smul,map_smul,nativeSourceWeightedDyad a ha,nativeSourceWeightedDyad b hb,smul_smul]

end QSampVerif.HNTest.NativeLabel
