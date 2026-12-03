import Theorems.Lem_QSampVerif_HNOrderedParityReadouts
import Theorems.Lem_QSampVerif_HNNativeParityAlgebra

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

theorem parityWithAux_swap (p q : ParityLabel 9) (s : ℂ)
    (h : parityMatrix p.1 p.2 * parityMatrix q.1 q.2 =
      s • (parityMatrix q.1 q.2 * parityMatrix p.1 p.2)) :
    parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      s • (parityWithAux q.1 q.2 * parityWithAux p.1 p.2) := by
  simp only [parityWithAux_tensor, ← liftBankMatrix_mul, h, liftBankMatrix_smul]

theorem parityWithAux_product (p q r : ParityLabel 9) (s : ℂ)
    (h : parityMatrix p.1 p.2 * parityMatrix q.1 q.2 = s • parityMatrix r.1 r.2) :
    parityWithAux p.1 p.2 * parityWithAux q.1 q.2 = s • parityWithAux r.1 r.2 := by
  simp only [parityWithAux_tensor, ← liftBankMatrix_mul, h, liftBankMatrix_smul]

theorem parityWithAux_commute_of_product (p q r : ParityLabel 9) (s : Bool)
    (h : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 = answerSign s • parityWithAux r.1 r.2) :
    parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2 := by
  have hAdj := congrArg Matrix.conjTranspose h
  have hSign : star (answerSign s) = answerSign s := by cases s <;> simp [answerSign]
  rw [Matrix.conjTranspose_mul, parityWithAux_hermitian, parityWithAux_hermitian,
    Matrix.conjTranspose_smul, hSign, parityWithAux_hermitian] at hAdj
  exact h.trans hAdj.symm

theorem parityProjector_eigen (p : ParityLabel 9) (a : Bool) :
    parityWithAux p.1 p.2 * parityProjector p.1 p.2 a = answerSign a • parityProjector p.1 p.2 a := by
  have h := parityWithAux_square p.1 p.2
  cases a
  · simp only [parityProjector, answerSign, Bool.false_eq_true, if_false, if_true, one_smul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, h, add_comm]
  · simp only [parityProjector, answerSign, if_true, neg_one_smul, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_neg, h, smul_neg]
    module

theorem parityWithAux_commutes_projector (p q : ParityLabel 9) (a : Bool)
    (h : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    parityWithAux p.1 p.2 * parityProjector q.1 q.2 a =
      parityProjector q.1 q.2 a * parityWithAux p.1 p.2 := by
  simp only [parityProjector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, h]

theorem parityProjectors_commute (p q : ParityLabel 9) (a b : Bool)
    (h : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    parityProjector p.1 p.2 a * parityProjector q.1 q.2 b =
      parityProjector q.1 q.2 b * parityProjector p.1 p.2 a := by
  let Q := parityProjector q.1 q.2 b
  change parityProjector p.1 p.2 a * Q = Q * parityProjector p.1 p.2 a
  have hQ : parityWithAux p.1 p.2 * Q = Q * parityWithAux p.1 p.2 :=
    parityWithAux_commutes_projector p q b h
  unfold parityProjector
  change ((2 : ℂ)⁻¹ • (1 + answerSign a • parityWithAux p.1 p.2)) * Q =
    Q * ((2 : ℂ)⁻¹ • (1 + answerSign a • parityWithAux p.1 p.2))
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hQ]

theorem jointParity_eigen_first (p q : ParityLabel 9) (a b : Bool) :
    parityWithAux p.1 p.2 * (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) =
      answerSign a • (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) := by
  rw [← Matrix.mul_assoc, parityProjector_eigen, Matrix.smul_mul]

theorem jointParity_eigen_second (p q : ParityLabel 9) (a b : Bool)
    (h : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    parityWithAux q.1 q.2 * (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) =
      answerSign b • (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) := by
  rw [← Matrix.mul_assoc, parityWithAux_commutes_projector q p a h.symm, Matrix.mul_assoc,
    parityProjector_eigen, Matrix.mul_smul]

theorem jointParity_eigen_product (p q r : ParityLabel 9) (a b s : Bool)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2)
    (hProd : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 = answerSign s • parityWithAux r.1 r.2) :
    parityWithAux r.1 r.2 * (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) =
      answerSign (xor s (xor a b)) • (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) := by
  let J := parityProjector p.1 p.2 a * parityProjector q.1 q.2 b
  have hJ : (parityWithAux p.1 p.2 * parityWithAux q.1 q.2) * J =
      (answerSign a * answerSign b) • J := by
    change (parityWithAux p.1 p.2 * parityWithAux q.1 q.2) *
      (parityProjector p.1 p.2 a * parityProjector q.1 q.2 b) = _
    rw [Matrix.mul_assoc, jointParity_eigen_second p q a b hComm, Matrix.mul_smul, jointParity_eigen_first,
      smul_smul, mul_comm (answerSign b)]
  have hS : answerSign s * answerSign s = 1 := by cases s <;> simp [answerSign]
  rw [hProd, Matrix.smul_mul] at hJ
  change parityWithAux r.1 r.2 * J = _
  calc
    _ = answerSign s • (answerSign s • (parityWithAux r.1 r.2 * J)) := by rw [smul_smul, hS, one_smul]
    _ = _ := by rw [hJ, smul_smul, answerSign_xor, answerSign_xor]

/-- Distinct outcome signs in the compatible left and right eigenspaces
force the finite-dimensional overlap to be zero. -/
theorem left_right_eigenspaces_zero {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (O J : Matrix ι ι ℂ) (a b : Bool)
    (hv : v ᵥ* O = answerSign a • v) (hJ : O * J = answerSign b • J) (hne : a ≠ b) :
    v ᵥ* J = 0 := by
  have h := calc
    answerSign a • (v ᵥ* J) = (v ᵥ* O) ᵥ* J := by rw [hv, Matrix.smul_vecMul]
    _ = v ᵥ* (O * J) := Matrix.vecMul_vecMul ..
    _ = answerSign b • (v ᵥ* J) := by rw [hJ, Matrix.vecMul_smul]
  have hz : answerSign a - answerSign b ≠ 0 := by
    cases a <;> cases b <;> first | contradiction | norm_num [answerSign]
  exact (smul_eq_zero.mp (show (answerSign a - answerSign b) • (v ᵥ* J) = 0 by
    rw [sub_smul, h, sub_self])).resolve_left hz

end

end QSampVerif.HNTest.NativeMeasurement
