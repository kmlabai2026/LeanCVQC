import Theorems.Lem_QSampVerif_HNNativeBasisKernel
import Theorems.Lem_QSampVerif_HNBasisEPRProduct
import Theorems.Lem_QSampVerif_HNNativeObservables

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- The single-site reflection induced by the native ordered axis readout. -/
def axisMatrix (w : Axis) : Matrix Bool Bool ℂ :=
  (bobLocalMeasurement w)ᴴ * (Matrix.diagonal answerSign * bobLocalMeasurement w)

private theorem apply1_product {n : ℕ} (U V : Matrix Bool Bool ℂ) (i : Fin n) (φ : QState n) :
    apply1 U i (apply1 V i φ) = apply1 (U * V) i φ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem apply1_identity {n : ℕ} (i : Fin n) (φ : QState n) :
    apply1 (1 : Matrix Bool Bool ℂ) i φ = φ := by
  funext x
  simp [apply1, Matrix.one_apply]

private theorem apply1_sign {n : ℕ} (i : Fin n) (φ : QState n) (x : Qubits n) :
    apply1 (Matrix.diagonal answerSign) i φ x = answerSign (x i) * φ x := by
  simp [apply1, Matrix.diagonal_apply]

private theorem bobAxisWord_inverse {n : ℕ} (i : Fin n) (w : Axis) (φ : QState n) :
    runLayered (inverseNativeCircuit [bobAxisWord i w]) φ = apply1 (bobLocalMeasurement w)ᴴ i φ := by
  let v := apply1 (bobLocalMeasurement w)ᴴ i φ
  have hu : bobLocalMeasurement w * (bobLocalMeasurement w)ᴴ = 1 :=
    mul_eq_one_comm.mp (bobLocalMeasurement_unitary w)
  have he : runLayered [bobAxisWord i w] v = φ := by
    change runLayer (bobAxisWord i w) v = _
    rw [bobAxisWord_run]
    unfold v
    rw [apply1_product, hu, apply1_identity]
  calc
    _ = runLayered (inverseNativeCircuit [bobAxisWord i w]) (runLayered [bobAxisWord i w] v) :=
      congrArg (runLayered _) he.symm
    _ = _ := inverseNativeCircuit_run _ _

/-- The native reflection word realizes precisely the single-site matrix,
including phase-sensitive Y, F and G. -/
theorem axisReflection_matrix {n : ℕ} (i : Fin n) (w : Axis) (φ : QState n) :
    runLayer (axisReflection i w) φ = apply1 (axisMatrix w) i φ := by
  rw [axisReflection_run, bobAxisWord_inverse]
  simp_rw [← apply1_sign i (apply1 (bobLocalMeasurement w) i φ)]
  rw [apply1_product, apply1_product]
  rw [axisMatrix, Matrix.mul_assoc]

private theorem sourceTag_difference (w : Axis) :
    sourceTagState (w, false) - sourceTagState (w, true) =
      (![pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG] : Fin 5 → Matrix Bool Bool ℂ) w := by
  rw [sourceTagState_formula, sourceTagState_formula]
  ext i j
  simp only [Bool.false_eq_true, if_false, if_true, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- The physical axis operator has the same named matrices as the source
projectors used elsewhere in the formalization. -/
theorem axisMatrix_eq (w : Axis) :
    axisMatrix w = (![pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG] : Fin 5 → Matrix Bool Bool ℂ) w := by
  rw [← sourceTag_difference w, ← bobLocalMeasurement_dyad w false, ← bobLocalMeasurement_dyad w true]
  ext i j
  rw [axisMatrix, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_mul,
    Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_bool, answerSign,
    Bool.false_eq_true, if_false, if_true]
  ring

theorem axisMatrix_measured (w : Axis) :
    bobLocalMeasurement w * axisMatrix w = Matrix.diagonal answerSign * bobLocalMeasurement w := by
  have hu : bobLocalMeasurement w * (bobLocalMeasurement w)ᴴ = 1 :=
    mul_eq_one_comm.mp (bobLocalMeasurement_unitary w)
  rw [axisMatrix, ← Matrix.mul_assoc, hu, Matrix.one_mul]

private theorem parityWord_fold (b : Basis 9) (mask : Qubits 9) (φ : QState 9) :
    runLayer (parityWord (b, mask)) φ =
      ((List.finRange 9).filter mask).foldl (fun f i => apply1 (axisMatrix (axes b i)) i f) φ := by
  unfold parityWord
  generalize (List.finRange 9).filter mask = w
  induction w generalizing φ with
  | nil => rfl
  | cons i w ih =>
    simp only [List.flatMap_cons, runLayer, List.foldl_append, List.foldl_cons]
    change runLayer (w.flatMap fun i => axisReflection i (axes b i))
      (runLayer (axisReflection i (axes b i)) φ) = _
    rw [axisReflection_matrix, ih]

def parityLocal (b : Basis 9) (mask : Qubits 9) (i : Fin 9) : Matrix Bool Bool ℂ :=
  if mask i then axisMatrix (axes b i) else 1

/-- Every native parity word has exactly the tensor entries of the measured
axis on selected sites and the identity on all other source sites. -/
theorem parityWord_tensor (b : Basis 9) (mask : Qubits 9) (x y : Qubits 9) :
    runLayer (parityWord (b, mask)) (Pi.single y 1) x =
      ∏ i : Fin 9, parityLocal b mask i (x i) (y i) := by
  let l := (List.finRange 9).filter mask
  have hMem (i : Fin 9) : i ∈ l ↔ mask i = true := by simp [l]
  let e := Function.Embedding.refl (Fin 9)
  have hR := rotations_single e (fun i => axisMatrix (axes b i)) l ((List.nodup_finRange 9).filter _) y x
  change l.foldl (fun f i => apply1 (axisMatrix (axes b i)) i f) (Pi.single y 1) x = _ at hR
  rw [parityWord_fold, hR]
  have hOff :
      (∀ j, (¬∃ i ∈ l, e i = j) → x j = y j) ↔ ∀ j, mask j = false → x j = y j := by
    constructor
    · intro h j hm
      apply h j
      rintro ⟨i, hi, he⟩
      change i = j at he
      subst i
      exact Bool.false_ne_true (hm.symm.trans ((hMem j).mp hi))
    · intro h j hn
      apply h j
      exact Bool.eq_false_of_not_eq_true (fun hm => hn ⟨j, (hMem j).mpr hm, rfl⟩)
  rw [if_congr hOff rfl rfl]
  by_cases hx : ∀ j, mask j = false → x j = y j
  · rw [if_pos hx]
    symm
    calc
      _ = ∏ i ∈ l.toFinset, parityLocal b mask i (x i) (y i) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro i _ hi
        have hm : mask i = false := Bool.eq_false_of_not_eq_true (fun h => hi (List.mem_toFinset.mpr ((hMem i).mpr h)))
        simp only [parityLocal, hm, Bool.false_eq_true, if_false, Matrix.one_apply, if_pos (hx i hm)]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i hi
        change parityLocal b mask i (x i) (y i) = axisMatrix (axes b i) (x i) (y i)
        rw [parityLocal, if_pos ((hMem i).mp (List.mem_toFinset.mp hi))]
  · rw [if_neg hx]
    push Not at hx
    obtain ⟨i, hi, hxy⟩ := hx
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa only [parityLocal, hi, Bool.false_eq_true, if_false] using
      (Matrix.one_apply_ne hxy : (1 : Matrix Bool Bool ℂ) (x i) (y i) = 0)

/-- The matrix of a full selected-word reflection on the nine live source sites. -/
def parityMatrix (b : Basis 9) (mask : Qubits 9) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  Matrix.of fun x y => ∏ i, parityLocal b mask i (x i) (y i)

/-- The ordered full-basis rotation before the copied readout. -/
def bankRotation (b : Basis 9) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  Matrix.of fun x y => ∏ i, bobLocalMeasurement (axes b i) (x i) (y i)

theorem parityMatrix_native (b : Basis 9) (mask : Qubits 9) :
    nativeSeedMatrix (Nat.le_refl 9) [parityWord (b, mask)] = parityMatrix b mask := by
  ext x y
  rw [nativeSeedMatrix_apply]
  have he : auxiliaryBasis (Nat.le_refl 9) y = y := by
    funext j
    exact Steane.replaceBits_inside (Fin.castLEEmb (Nat.le_refl 9)) (fun _ => false) y j
  rw [auxiliarySeed_single, he]
  exact parityWord_tensor b mask x y

theorem sign_sum {ι : Type*} (s : Finset ι) (b : ι → Bool) :
    answerSign (∑ i ∈ s, b i) = ∏ i ∈ s, answerSign (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [answerSign]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    change answerSign (xor (b i) (∑ j ∈ s, b j)) = _
    rw [answerSign_xor, ih]

/-- The reported parity diagonalizes the implemented native parity word in
every mixed or pure basis. -/
theorem parityMatrix_measured (b : Basis 9) (mask : Qubits 9) :
    bankRotation b * parityMatrix b mask =
      Matrix.diagonal (fun x => answerSign (dotBits x mask)) * bankRotation b := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [bankRotation, parityMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin 9) (t : Bool) =>
    bobLocalMeasurement (axes b j) (x j) t * parityLocal b mask j t (y j))]
  rw [dotBits, sign_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hEntry :
      (∑ t : Bool, bobLocalMeasurement (axes b j) (x j) t * parityLocal b mask j t (y j)) =
        (bobLocalMeasurement (axes b j) * parityLocal b mask j) (x j) (y j) :=
    (Matrix.mul_apply ..).symm
  rw [hEntry]
  cases hm : mask j
  · simp [parityLocal, hm, answerSign]
  · rw [parityLocal, if_pos hm, axisMatrix_measured, Matrix.diagonal_mul, Bool.and_true]

theorem axisMatrix_hermitian (w : Axis) : (axisMatrix w)ᴴ = axisMatrix w := by
  have hStar : star answerSign = answerSign := by
    funext a
    cases a <;> simp [answerSign]
  simp only [axisMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    hStar, Matrix.mul_assoc]

theorem parityMatrix_hermitian (b : Basis 9) (mask : Qubits 9) :
    (parityMatrix b mask)ᴴ = parityMatrix b mask := by
  ext x y
  simp only [parityMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hm : mask j
  · simp [parityLocal, hm, Matrix.one_apply, eq_comm]
  · rw [parityLocal, if_pos hm]
    exact congrFun (congrFun (axisMatrix_hermitian (axes b j)) (x j)) (y j)

end

end QSampVerif.HNTest.NativeMeasurement
