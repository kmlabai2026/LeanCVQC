import Theorems.Lem_QSampVerif_NativeSourceIdealWindowCipherRecords
import Theorems.Lem_QSampVerif_NativeSourceRecordedDyadCast

set_option autoImplicit false
set_option maxRecDepth 12300
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativePacket
open scoped Classical BigOperators Matrix
attribute [local irreducible] nativeSourceOriginalPacket nativeCompleteSourceCall nativeMarkedSecondLinear

private theorem nativeSourceIdealWindow_fixedDensity_of_before {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (history : List NativeSourcePublicRecord)
    (hIdeal : (choose k history).ideal = true) (ψ χ : QState (nativeSourceWidth n k))
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ)
    (hKet : before *ᵥ ψ = χ) (hDensity : before * Matrix.vecMulVec ψ (star ψ) * beforeᴴ = ρ) :
    let c := choose k history
    nativeRetainedSecondTransform (n := n) k (next k) c.anchor
      (nativeSourcePublicTransform (n := n) S κ L first next choose k (Finsupp.single history ρ)) =
      nativeSourceIdealDrawAverage (n := n) k S κ L (first k) (next k) c history χ := by
  subst χ
  subst ρ
  exact nativeSourceIdealWindow_fixedCipherTwirlRecords (n := n) S κ L k first next choose history hIdeal before ψ

/-- The original ideal window on a pure input is the independent
average of its fixed cipher and twirl densities. -/
theorem nativeSourceIdealWindow_fixedDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (history : List NativeSourcePublicRecord)
    (hIdeal : (choose k history).ideal = true) (ψ : QState (nativeSourceWidth n k)) :
    let c := choose k history
    nativeRetainedSecondTransform (n := n) k (next k) c.anchor
      (nativeSourcePublicTransform (n := n) S κ L first next choose k (nativeSourceRecordDyad (n := n) (k := k) history ψ)) =
      nativeSourceIdealDrawAverage (n := n) k S κ L (first k) (next k) c history ψ := by
  intro c
  let mat : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ := 1
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hDensity : mat * ρ * matᴴ = ρ := by simp only [mat, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hKet : mat *ᵥ ψ = ψ := Matrix.one_mulVec ψ
  exact nativeSourceIdealWindow_fixedDensity_of_before (n := n) k S κ L first next choose history hIdeal ψ ψ mat ρ hKet hDensity

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
