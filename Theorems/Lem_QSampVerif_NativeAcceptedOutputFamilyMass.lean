import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix ComplexOrder

/-- Positive exceptional rows may enter the original accepted readout
at their own cut clocks. Summing their output masses charges at most
the sum of the original row traces. -/
theorem nativeAcceptedOutput_familyMass_le {I O : Type*}
    [Fintype I] [Fintype O] [DecidableEq O]
    (P : Prover) (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (next : I → Transcript → Str) (output : I → Transcript → Option O)
    (start rounds : I → ℕ) (past : I → Transcript)
    (ρ : I → Matrix (Qubits P.n) (Qubits P.n) ℂ) (hPos : ∀ i, (ρ i).PosSemidef) :
    let Y (o : O) := ∑ i, weight i *
      (nativeAcceptedOutput P (next i) (output i) (start i) (rounds i) (past i) (ρ i) o).re
    (∀ o, 0 ≤ Y o) ∧ (∑ o, Y o) ≤ ∑ i, weight i * (ρ i).trace.re := by
  intro Y
  constructor
  · intro o
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hWeight i)
      (nativeAcceptedOutput_nonneg P (next i) (output i) (start i) (rounds i) (past i) _ (hPos i) o)
  · unfold Y
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (nativeAcceptedOutput_total_le P (next i) (output i) (start i) (rounds i) (past i) _ (hPos i)) (hWeight i)

end QSampVerif.NativeFixedTranscript
