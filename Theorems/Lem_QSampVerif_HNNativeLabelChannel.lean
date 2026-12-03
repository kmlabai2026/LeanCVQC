import Theorems.Lem_QSampVerif_HNNativeLabelLayout

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix Kronecker

/-- Read a specified raw label and keep the output data, flag and remaining
memory indexed in the same coordinates as the input source. -/
noncomputable def retainedReportDensity {n : ℕ} (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ :=
  let e p := Steane.replaceBits (retainedLabelLayout n).report ((retainedLayoutBasis n).symm p) v
  ρ.submatrix e e

private theorem retainedReportDensity_dyad {n : ℕ} (v : Qubits 9)
    (ψ φ : QState (regularTagWidth n)) :
    retainedReportDensity v (Matrix.vecMulVec ψ (star φ)) =
      Matrix.vecMulVec
        (fun p => reportSlice (retainedLabelLayout n) v ψ ((retainedLayoutBasis n).symm p))
        (star (fun p => reportSlice (retainedLabelLayout n) v φ ((retainedLayoutBasis n).symm p))) := by
  ext x y
  simp [retainedReportDensity, reportSlice, Matrix.vecMulVec_apply]

/-- The unnormalized labelled density branch of the native measurement is
the exact double-sided ideal projector, including on off-diagonal source dyads. -/
theorem retainedReconstruction_dyad {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ φ : QState (regularTagWidth n))
    (hψ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0)
    (hφ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → φ x = 0) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    retainedReportDensity v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
      (Matrix.vecMulVec ψ (star φ))) =
      P * retainedReportDensity (fun _ => false) (Matrix.vecMulVec ψ (star φ)) * Pᴴ := by
  simp only [nativeWordChannel_dyad, retainedReportDensity_dyad,
    retainedReconstruction_projector _ _ _ hψ, retainedReconstruction_projector _ _ _ hφ,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

end QSampVerif.HNTest.NativeLabel
