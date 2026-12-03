import Theorems.Lem_QSampVerif_HNNativeParityAlgebra
import Theorems.Lem_QSampVerif_HNParityWithAuxiliaries
import Theorems.Lem_QSampVerif_ExtendedPauliMatrices

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private theorem axisX : axisMatrix X = pauliX := axisMatrix_eq X
private theorem axisY : axisMatrix Y = pauliY := axisMatrix_eq Y
private theorem axisF : axisMatrix F = sourceAxisF := axisMatrix_eq F
private theorem axisG : axisMatrix G = sourceAxisG := axisMatrix_eq G

private theorem local_conjugation_Y :
    axisMatrix Y * axisMatrix G * axisMatrix Y = axisMatrix F := by
  rw [axisY, axisG, axisF]
  ext x y
  cases x <;> cases y <;>
    simp [sourceAxisG, sourceAxisF, pauliX, pauliY, Matrix.mul_apply, Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem local_conjugation_G :
    axisMatrix G * axisMatrix X * axisMatrix G = axisMatrix Y := by
  rw [axisG, axisX, axisY, ExtendedPauli.g_conjugates_x, ExtendedPauli.derived_y]

private theorem axisG_square : axisMatrix G * axisMatrix G = 1 := by
  rw [axisG, ExtendedPauli.g_square]

private theorem parityMatrix_three (a b c : ParityLabel 9) (x y : Qubits 9) :
    (parityMatrix a.1 a.2 * parityMatrix b.1 b.2 * parityMatrix c.1 c.2) x y =
      ∏ i : Fin 9, (parityLocal a.1 a.2 i * parityLocal b.1 b.2 i *
        parityLocal c.1 c.2 i) (x i) (y i) := by
  have h₂ (u v : Qubits 9) :
      (parityMatrix a.1 a.2 * parityMatrix b.1 b.2) u v =
        ∏ i : Fin 9, (parityLocal a.1 a.2 i * parityLocal b.1 b.2 i) (u i) (v i) := by
    rw [Matrix.mul_apply]
    simp only [parityMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
    simp only [Matrix.mul_apply, Fintype.prod_sum]
  rw [Matrix.mul_apply]
  simp_rw [h₂]
  simp only [parityMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  conv_rhs =>
    arg 2
    ext i
    rw [Matrix.mul_apply]
  rw [Fintype.prod_sum]

private theorem sourceConjugation_local (relation : Fin 3) (a b : Qubits 9) (i : Fin 9) :
    let p := sourceConjugationLabels relation a b
    parityLocal p.2.2.1 p.2.2.2 i * parityLocal p.1.1 p.1.2 i * parityLocal p.2.2.1 p.2.2.2 i =
      parityLocal p.2.1.1 p.2.1.2 i := by
  fin_cases relation
  · cases ha : a i <;> simp [sourceConjugationLabels, parityLocal, axes, ha, local_conjugation_Y]
  · cases ha : a i <;> simp [sourceConjugationLabels, parityLocal, axes, ha, local_conjugation_G]
  · cases ha : a i <;> cases hb : b i <;>
      simp [sourceConjugationLabels, parityLocal, axes, mixedFromBits, ha, hb,
        local_conjugation_G, axisG_square]

/-- The exact three source conjugation relations, including the two independent
masks in the mixed-axis branch. -/
theorem sourceConjugation_matrix (relation : Fin 3) (a b : Qubits 9) :
    let p := sourceConjugationLabels relation a b
    parityWithAux p.2.2.1 p.2.2.2 * parityWithAux p.1.1 p.1.2 * parityWithAux p.2.2.1 p.2.2.2 =
      parityWithAux p.2.1.1 p.2.1.2 := by
  let p := sourceConjugationLabels relation a b
  change parityWithAux p.2.2.1 p.2.2.2 * parityWithAux p.1.1 p.1.2 * parityWithAux p.2.2.1 p.2.2.2 = _
  simp only [parityWithAux_tensor, ← liftBankMatrix_mul]
  congr 1
  ext x y
  rw [parityMatrix_three p.2.2 p.1 p.2.2]
  change _ = ∏ i : Fin 9, parityLocal p.2.1.1 p.2.1.2 i (x i) (y i)
  apply Finset.prod_congr rfl
  intro i _
  rw [sourceConjugation_local relation a b i]

end

end QSampVerif.HNTest.NativeMeasurement
