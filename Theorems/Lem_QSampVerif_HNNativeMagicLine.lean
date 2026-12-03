import Theorems.Lem_QSampVerif_HNNativeSquareOperators
import Theorems.Lem_QSampVerif_HNOrderedObservableReadouts

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

abbrev SourceOperator := Matrix (Qubits 11) (Qubits 11) ℂ

/-- The two small observables tested by a Magic Square share an independent
auxiliary X/Z pair, and anticommute with one another. -/
structure MagicSquarePair (a b : Small 9) : Prop where
  squareA : observableMatrix (.small a) * observableMatrix (.small a) = 1
  squareB : observableMatrix (.small b) * observableMatrix (.small b) = 1
  commuteAX : Commute (observableMatrix (.small a)) (sourceAuxX squareFlag)
  commuteAZ : Commute (observableMatrix (.small a)) (sourceAuxZ squareFlag)
  commuteBX : Commute (observableMatrix (.small b)) (sourceAuxX squareFlag)
  commuteBZ : Commute (observableMatrix (.small b)) (sourceAuxZ squareFlag)
  anti : observableMatrix (.small b) * observableMatrix (.small a) =
    -(observableMatrix (.small a) * observableMatrix (.small b))

/-- A physical cell can be addressed either by its original small label or
by its Magic Square coordinates. -/
theorem observableMatrix_cell (a b : Small 9) (i j : Fin 3) :
    observableMatrix (cell a b i j) =
      squareOperators (observableMatrix (.small a)) (observableMatrix (.small b))
        (sourceAuxX squareFlag) (sourceAuxZ squareFlag) i j := by
  by_cases hA : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := hA
    rfl
  · by_cases hB : i = 1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hB
      rfl
    · rw [cell, if_neg hA, if_neg hB, observableMatrix_square]

def magicLineCell (a b : Small 9) (column : Bool) (line slot : Fin 3) : Observable 9 :=
  if column then cell a b slot line else cell a b line slot

private theorem magicLine_op (a b : Small 9) (column : Bool) (line slot : Fin 3) :
    observableMatrix (magicLineCell a b column line slot) =
      lineOperator (observableMatrix (.small a)) (observableMatrix (.small b))
        (sourceAuxX squareFlag) (sourceAuxZ squareFlag) column line slot := by
  cases column
  · exact observableMatrix_cell a b line slot
  · exact observableMatrix_cell a b slot line

theorem magicLine_square (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line slot : Fin 3) :
    observableMatrix (magicLineCell a b column line slot) *
      observableMatrix (magicLineCell a b column line slot) = 1 := by
  rw [magicLine_op, lineOperator]
  cases column
  · exact squareOperators_involutions _ _ _ _ h.commuteAX h.commuteAZ h.commuteBX h.commuteBZ h.anti
      (sourceAux_anticommute squareFlag) h.squareA h.squareB (sourceAuxX_square squareFlag) (sourceAuxZ_square squareFlag) line slot
  · exact squareOperators_involutions _ _ _ _ h.commuteAX h.commuteAZ h.commuteBX h.commuteBZ h.anti
      (sourceAux_anticommute squareFlag) h.squareA h.squareB (sourceAuxX_square squareFlag) (sourceAuxZ_square squareFlag) slot line

theorem observable_hermitian_of_square (q : Observable 9) (h : observableMatrix q * observableMatrix q = 1) :
    (observableMatrix q)ᴴ = observableMatrix q := by
  calc
    _ = (observableMatrix q)ᴴ * (observableMatrix q * observableMatrix q) := by rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, observableMatrix_unitary, Matrix.one_mul]

private theorem magicLine_commute (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line : Fin 3)
    (i j : Fin 3) : Commute (observableMatrix (magicLineCell a b column line i))
      (observableMatrix (magicLineCell a b column line j)) := by
  let A := observableMatrix (.small a)
  let B := observableMatrix (.small b)
  let X := sourceAuxX squareFlag
  let Z := sourceAuxZ squareFlag
  let M := lineOperator A B X Z column line
  rw [magicLine_op, magicLine_op]
  change Commute (M i) (M j)
  have h01 : Commute (M 0) (M 1) :=
    square_line_commute_first_two A B X Z h.commuteAX h.commuteAZ h.commuteBX h.commuteBZ h.anti
      (sourceAux_anticommute squareFlag) column line
  have hThird : M 1 * M 0 = if column && (line == 2) then -(M 2) else M 2 :=
    square_line_signed_third A B X Z h.anti column line
  have h02 : Commute (M 0) (M 2) := by
    have he := h01.mul_right (Commute.refl (M 0))
    by_cases hs : (column && (line == 2)) = true
    · rw [if_pos hs] at hThird
      rw [hThird] at he
      simpa only [neg_neg] using he.neg_right
    · rw [if_neg hs] at hThird
      rwa [hThird] at he
  have h12 : Commute (M 1) (M 2) := by
    have he := (Commute.refl (M 1)).mul_right h01.symm
    by_cases hs : (column && (line == 2)) = true
    · rw [if_pos hs] at hThird
      rw [hThird] at he
      simpa only [neg_neg] using he.neg_right
    · rw [if_neg hs] at hThird
      rwa [hThird] at he
  fin_cases i <;> fin_cases j <;>
    first | exact Commute.refl _ | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h12 | exact h12.symm

private theorem magicLine_product (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line : Fin 3) :
    let M i := observableMatrix (magicLineCell a b column line i)
    M 2 * (M 1 * M 0) = answerSign (column && (line == 2)) • (1 : SourceOperator) := by
  dsimp only
  simp only [magicLine_op]
  rw [square_line_product _ _ _ _ h.commuteAX h.commuteAZ h.commuteBX h.commuteBZ h.anti
    (sourceAux_anticommute squareFlag) h.squareA h.squareB (sourceAuxX_square squareFlag) (sourceAuxZ_square squareFlag)]
  cases (column && (line == 2)) <;> simp [answerSign]

theorem observableProjector_hermitian (q : Observable 9) (a : Bool)
    (h : observableMatrix q * observableMatrix q = 1) : (observableProjector q a)ᴴ = observableProjector q a := by
  cases a <;> simp [observableProjector, answerSign, Matrix.conjTranspose_smul, observable_hermitian_of_square q h]

theorem observableProjector_eigen (q : Observable 9) (a : Bool)
    (h : observableMatrix q * observableMatrix q = 1) :
    observableMatrix q * observableProjector q a = answerSign a • observableProjector q a := by
  cases a
  · simp only [observableProjector, answerSign, Bool.false_eq_true, if_false, one_smul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, h, add_comm]
  · simp only [observableProjector, answerSign, if_true, neg_one_smul, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_neg, h]
    module

theorem observable_commute_projector (p q : Observable 9) (a : Bool)
    (h : Commute (observableMatrix p) (observableMatrix q)) :
    Commute (observableMatrix p) (observableProjector q a) := by
  show observableMatrix p * observableProjector q a = observableProjector q a * observableMatrix p
  simp only [observableProjector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, h.eq]

theorem observableProjectors_commute (p q : Observable 9) (a b : Bool)
    (h : Commute (observableMatrix p) (observableMatrix q)) :
    Commute (observableProjector p a) (observableProjector q b) := by
  let Q := observableProjector q b
  have he : observableMatrix p * Q = Q * observableMatrix p := (observable_commute_projector p q b h).eq
  show observableProjector p a * Q = Q * observableProjector p a
  change ((2 : ℂ)⁻¹ • (1 + answerSign a • observableMatrix p)) * Q =
    Q * ((2 : ℂ)⁻¹ • (1 + answerSign a • observableMatrix p))
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, he]

/-- The three ordered physical projections for one line and one outcome. -/
def magicLineProjector (a b : Small 9) (column : Bool) (line : Fin 3) (s : Qubits 3) : SourceOperator :=
  observableProjector (magicLineCell a b column line 2) (s 2) *
    (observableProjector (magicLineCell a b column line 1) (s 1) *
      observableProjector (magicLineCell a b column line 0) (s 0))

theorem magicLineProjector_hermitian (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line : Fin 3)
    (s : Qubits 3) : (magicLineProjector a b column line s)ᴴ = magicLineProjector a b column line s := by
  let q i := magicLineCell a b column line i
  let P i := observableProjector (q i) (s i)
  change (P 2 * (P 1 * P 0))ᴴ = P 2 * (P 1 * P 0)
  have he (i : Fin 3) : (P i)ᴴ = P i := observableProjector_hermitian (q i) (s i) (magicLine_square a b h column line i)
  have hComm (i j : Fin 3) : P i * P j = P j * P i :=
    (observableProjectors_commute (q i) (q j) (s i) (s j) (magicLine_commute a b h column line i j)).eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, he, he, he, hComm 0 1]
  calc
    _ = P 1 * (P 0 * P 2) := Matrix.mul_assoc _ _ _
    _ = P 1 * (P 2 * P 0) := by rw [hComm 0 2]
    _ = _ := by rw [← Matrix.mul_assoc, hComm 1 2, Matrix.mul_assoc]

theorem magicLineProjector_eigen (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line slot : Fin 3)
    (s : Qubits 3) :
    observableMatrix (magicLineCell a b column line slot) * magicLineProjector a b column line s =
      answerSign (s slot) • magicLineProjector a b column line s := by
  let q i := magicLineCell a b column line i
  let M i := observableMatrix (q i)
  let P i := observableProjector (q i) (s i)
  change M slot * (P 2 * (P 1 * P 0)) = answerSign (s slot) • (P 2 * (P 1 * P 0))
  have ht (i : Fin 3) : M i * P i = answerSign (s i) • P i :=
    observableProjector_eigen (q i) (s i) (magicLine_square a b h column line i)
  have hs (i j : Fin 3) : M i * P j = P j * M i :=
    (observable_commute_projector (q i) (q j) (s j) (magicLine_commute a b h column line i j)).eq
  fin_cases slot
  · change M 0 * (P 2 * (P 1 * P 0)) = answerSign (s 0) • (P 2 * (P 1 * P 0))
    rw [← Matrix.mul_assoc, hs 0 2, Matrix.mul_assoc, ← Matrix.mul_assoc (M 0), hs 0 1,
      Matrix.mul_assoc (P 1), ht 0, Matrix.mul_smul, Matrix.mul_smul]
  · change M 1 * (P 2 * (P 1 * P 0)) = answerSign (s 1) • (P 2 * (P 1 * P 0))
    rw [← Matrix.mul_assoc, hs 1 2, Matrix.mul_assoc, ← Matrix.mul_assoc (M 1), ht 1,
      Matrix.smul_mul, Matrix.mul_smul]
  · change M 2 * (P 2 * (P 1 * P 0)) = answerSign (s 2) • (P 2 * (P 1 * P 0))
    rw [← Matrix.mul_assoc, ht 2, Matrix.smul_mul]

theorem answerSign_injective : Function.Injective answerSign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [answerSign] at h

theorem adjoint_eigen (M J : SourceOperator) (s : Bool)
    (hM : Mᴴ = M) (hJ : Jᴴ = J) (hEigen : M * J = answerSign s • J) :
    J * M = answerSign s • J := by
  have he := congrArg Matrix.conjTranspose hEigen
  change (M * J)ᴴ = (answerSign s • J)ᴴ at he
  have hs : star (answerSign s) = answerSign s := by cases s <;> simp [answerSign]
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hM, hJ, hs] at he

theorem matrix_eigen_conflict (M A B : SourceOperator) (s t : Bool)
    (hA : A * M = answerSign s • A) (hB : M * B = answerSign t • B) (h : s ≠ t) :
    A * B = 0 := by
  have he : answerSign s • (A * B) = answerSign t • (A * B) := by
    calc
      _ = (A * M) * B := by rw [hA, Matrix.smul_mul]
      _ = A * (M * B) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [hB, Matrix.mul_smul]
  have hn : answerSign s - answerSign t ≠ 0 := sub_ne_zero.mpr (fun he => h (answerSign_injective he))
  exact (smul_eq_zero.mp (show (answerSign s - answerSign t) • (A * B) = 0 by
    rw [sub_smul, he, sub_self])).resolve_left hn

theorem observableProjector_conflicting (q : Observable 9) (a b : Bool)
    (hSq : observableMatrix q * observableMatrix q = 1) (h : a ≠ b) :
    observableProjector q a * observableProjector q b = 0 :=
  matrix_eigen_conflict (observableMatrix q) _ _ a b
    (adjoint_eigen _ _ a (observable_hermitian_of_square q hSq)
      (observableProjector_hermitian q a hSq) (observableProjector_eigen q a hSq))
    (observableProjector_eigen q b hSq) h

theorem magicLineProjector_conflicting (a b : Small 9) (h : MagicSquarePair a b) (column : Bool)
    (line : Fin 3) (s t : Qubits 3) (slot : Fin 3) (hDiff : s slot ≠ t slot) :
    magicLineProjector a b column line s * magicLineProjector a b column line t = 0 :=
  matrix_eigen_conflict (observableMatrix (magicLineCell a b column line slot)) _ _ (s slot) (t slot)
    (adjoint_eigen _ _ (s slot)
      (observable_hermitian_of_square _ (magicLine_square a b h column line slot))
      (magicLineProjector_hermitian a b h column line s) (magicLineProjector_eigen a b h column line slot s))
    (magicLineProjector_eigen a b h column line slot t) hDiff

/-- A report with the wrong signed product has zero live amplitude. -/
theorem magicLineProjector_wrong_parity (a b : Small 9) (h : MagicSquarePair a b) (column : Bool) (line : Fin 3)
    (s : Qubits 3) (hn : xor (xor (s 0) (s 1)) (s 2) ≠ (column && (line == 2))) :
    magicLineProjector a b column line s = 0 := by
  let M i := observableMatrix (magicLineCell a b column line i)
  let J := magicLineProjector a b column line s
  have hE (i : Fin 3) : M i * J = answerSign (s i) • J := magicLineProjector_eigen a b h column line i s
  have hCmp : answerSign (column && (line == 2)) • J = answerSign (xor (xor (s 0) (s 1)) (s 2)) • J := by
    calc
      _ = (M 2 * (M 1 * M 0)) * J := by rw [magicLine_product a b h column line, Matrix.smul_mul, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc (M 1), hE 0, Matrix.mul_smul, hE 1, Matrix.mul_smul,
          Matrix.mul_smul, hE 2, smul_smul, smul_smul, answerSign_xor, answerSign_xor]
  have hd : answerSign (column && (line == 2)) - answerSign (xor (xor (s 0) (s 1)) (s 2)) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hn (answerSign_injective he).symm)
  exact (smul_eq_zero.mp (show (answerSign (column && (line == 2)) -
      answerSign (xor (xor (s 0) (s 1)) (s 2))) • J = 0 by rw [sub_smul, hCmp, sub_self])).resolve_left hd

end

end QSampVerif.HNTest.NativeMeasurement
