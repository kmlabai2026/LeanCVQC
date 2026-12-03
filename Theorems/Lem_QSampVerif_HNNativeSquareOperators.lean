import Theorems.Lem_QSampVerif_HNNativeSmallOperators
import Theorems.Lem_QSampVerif_HNNativeSquareAlgebra

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev hFit : 11 ≤ observableWidth := by decide
private abbrev Operator := Matrix (Qubits 11) (Qubits 11) ℂ

private theorem live_append (u v : List (Instr observableWidth)) (A B : Operator)
    (ha : ∀ ψ : QState 11, runLayer u (auxiliarySeed hFit ψ) = auxiliarySeed hFit (A *ᵥ ψ))
    (hb : ∀ ψ : QState 11, runLayer v (auxiliarySeed hFit ψ) = auxiliarySeed hFit (B *ᵥ ψ))
    (ψ : QState 11) :
    runLayer (u ++ v) (auxiliarySeed hFit ψ) = auxiliarySeed hFit ((B * A) *ᵥ ψ) := by
  have he : runLayer (u ++ v) (auxiliarySeed hFit ψ) =
      runLayer v (runLayer u (auxiliarySeed hFit ψ)) := List.foldl_append ..
  rw [he, ha, hb, Matrix.mulVec_mulVec]

/-- All nine actual Magic Square words have the operators in the paper's
table, with the physical instruction order accounted for. -/
theorem observableMatrix_square (a b : Small 9) (r c : Fin 3) :
    observableMatrix (.magic a b r c) =
      squareOperators (observableMatrix (.small a)) (observableMatrix (.small b))
        (sourceAuxX squareFlag) (sourceAuxZ squareFlag) r c := by
  let A := observableMatrix (.small a)
  let B := observableMatrix (.small b)
  let X := sourceAuxX squareFlag
  let Z := sourceAuxZ squareFlag
  have hA (ψ : QState 11) : runLayer (smallWord a) (auxiliarySeed hFit ψ) = auxiliarySeed hFit (A *ᵥ ψ) :=
    observableMatrix_run (.small a) ψ
  have hB (ψ : QState 11) : runLayer (smallWord b) (auxiliarySeed hFit ψ) = auxiliarySeed hFit (B *ᵥ ψ) :=
    observableMatrix_run (.small b) ψ
  have hX (ψ : QState 11) : runLayer [.x squareWire] (auxiliarySeed hFit ψ) = auxiliarySeed hFit (X *ᵥ ψ) := by
    have h := observableMatrix_run (.magic a b 0 0) ψ
    rwa [observableMatrix_squareX] at h
  have hZ (ψ : QState 11) : runLayer [.s squareWire, .s squareWire] (auxiliarySeed hFit ψ) =
      auxiliarySeed hFit (Z *ᵥ ψ) := by
    have h := observableMatrix_run (.magic a b 1 1) ψ
    rwa [observableMatrix_squareZ] at h
  have hXA := live_append _ _ X A hX hA
  have hXB := live_append _ _ X B hX hB
  have hBZ := live_append _ _ B Z hB hZ
  have hAZ := live_append _ _ A Z hA hZ
  fin_cases r <;> fin_cases c
  · exact observableMatrix_squareX a b
  · rfl
  · exact observableMatrix_eq_of_run _ _ hXA
  · rfl
  · exact observableMatrix_squareZ a b
  · exact observableMatrix_eq_of_run _ _ hBZ
  · exact observableMatrix_eq_of_run _ _ hXB
  · exact observableMatrix_eq_of_run _ _ hAZ
  · exact observableMatrix_eq_of_run _ _ (live_append _ _ (B * X) (Z * A) hXB hAZ)

end

end QSampVerif.HNTest.NativeMeasurement
