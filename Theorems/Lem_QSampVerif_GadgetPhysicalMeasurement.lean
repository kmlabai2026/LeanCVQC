import Theorems.Lem_QSampVerif_GadgetWholePair
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev WMat (n : ℕ) := Matrix (Word n) (Word n) ℂ

/-- The physical Hadamard on all coordinates in the binary-word basis. -/
noncomputable def wordHadamard (n : ℕ) : WMat n :=
  Matrix.of fun x y => plusTrapAmplitude n * PauliBinary.sign (x ⬝ᵥ y)

theorem wordHadamard_apply {n : ℕ} (ψ : Word n → ℂ) :
    wordHadamard n *ᵥ ψ = binaryWalsh ψ := by
  funext x
  simp only [Matrix.mulVec, dotProduct, wordHadamard, Matrix.of_apply, binaryWalsh,
    mul_assoc, Finset.mul_sum]

private theorem word_add_eq_zero_iff {n : ℕ} (x y : Word n) : x + y = 0 ↔ x = y := by
  have hh : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
  constructor
  · intro h
    funext i
    exact (hh _ _).mp (congrFun h i)
  · rintro rfl
    funext i
    exact (hh _ _).mpr rfl

private theorem wordHadamard_scale (n : ℕ) :
    plusTrapAmplitude n ^ 2 * (Fintype.card (Word n) : ℂ) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by exact_mod_cast hs
  simp only [plusTrapAmplitude, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat, Complex.ofReal_inv]
  rw [← pow_mul, mul_comm n 2, pow_mul, inv_pow, he, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]

/-- The physically indexed Walsh matrix is an involution. -/
theorem wordHadamard_sq (n : ℕ) : wordHadamard n * wordHadamard n = 1 := by
  classical
  ext x z
  have h (y : Word n) : wordHadamard n x y * wordHadamard n y z =
      plusTrapAmplitude n ^ 2 * PauliBinary.sign ((x + z) ⬝ᵥ y) := by
    simp only [wordHadamard, Matrix.of_apply, add_dotProduct, PauliBinary.sign_add, dotProduct_comm y z]
    ring
  simp only [Matrix.mul_apply, h, ← Finset.mul_sum, sum_character_all_words, word_add_eq_zero_iff,
    Matrix.one_apply]
  split
  · exact wordHadamard_scale n
  · simp

/-- Apply H on the second group selected by the public frame. -/
noncomputable def basisRotate {w a b : ℕ} (e : Word w ≃+ Word a × Word b) : WMat w :=
  ((1 : WMat a) ⊗ₖ wordHadamard b).submatrix e e

/-- Measure the complementary group in X, with the marked group read in Z. -/
noncomputable def basisComplement {w a b : ℕ} (e : Word w ≃+ Word a × Word b) : WMat w :=
  (wordHadamard a ⊗ₖ (1 : WMat b)).submatrix e e

private theorem split_card {w a b : ℕ} (e : Word w ≃+ Word a × Word b) : w = a + b := by
  have h := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add] at h
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) h

private theorem wordHadamard_split {w a b : ℕ} (e : Word w ≃+ Word a × Word b)
    (hDot : ∀ x y, x ⬝ᵥ y = (e x).1 ⬝ᵥ (e y).1 + (e x).2 ⬝ᵥ (e y).2) :
    wordHadamard w = (wordHadamard a ⊗ₖ wordHadamard b).submatrix e e := by
  ext x y
  have hs : plusTrapAmplitude w = plusTrapAmplitude a * plusTrapAmplitude b := by
    simp only [plusTrapAmplitude, split_card e, pow_add]
  simp only [wordHadamard, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    hs, hDot, PauliBinary.sign_add]
  ring

/-- Measuring X after the public rotation measures X only on the complementary
physical coordinates. -/
theorem wordHadamard_mul_basisRotate {w a b : ℕ} (e : Word w ≃+ Word a × Word b)
    (hDot : ∀ x y, x ⬝ᵥ y = (e x).1 ⬝ᵥ (e y).1 + (e x).2 ⬝ᵥ (e y).2) :
    wordHadamard w * basisRotate e = basisComplement e := by
  rw [wordHadamard_split e hDot, basisRotate, basisComplement]
  change (wordHadamard a ⊗ₖ wordHadamard b).submatrix e.toEquiv e.toEquiv *
    ((1 : WMat a) ⊗ₖ wordHadamard b).submatrix e.toEquiv e.toEquiv = _
  rw [Matrix.submatrix_mul_equiv _ _ e.toEquiv, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, wordHadamard_sq]
  rfl

theorem basisRotate_sq {w a b : ℕ} (e : Word w ≃+ Word a × Word b) :
    basisRotate e * basisRotate e = 1 := by
  let M := (1 : WMat a) ⊗ₖ wordHadamard b
  change M.submatrix e.toEquiv e.toEquiv * M.submatrix e.toEquiv e.toEquiv = _
  rw [Matrix.submatrix_mul_equiv _ _ e.toEquiv]
  dsimp only [M]
  rw [← Matrix.mul_kronecker_mul,
    Matrix.one_mul, wordHadamard_sq, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem productSplit_word {w a b : ℕ} (e : Word w ≃+ Word a × Word b)
    (ψ : Word w → ℂ) (x : Word w) :
    (basisRotate e *ᵥ ψ) x = mixedSingleWalsh e ψ x := by
  change (∑ y, ((1 : WMat a) ⊗ₖ wordHadamard b) (e x) (e y) * ψ y) = _
  have h := Equiv.sum_comp e.toEquiv.symm (fun y => ((1 : WMat a) ⊗ₖ wordHadamard b) (e x) (e y) * ψ y)
  rw [← h]
  change (∑ t : Word a × Word b, ((1 : WMat a) ⊗ₖ wordHadamard b) (e x) (e (e.symm t)) *
    ψ (e.symm t)) = _
  simp only [AddEquiv.apply_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have hFirst (u : Word a) :
      (∑ v : Word b, if (e x).1 = u then wordHadamard b (e x).2 v * ψ (e.symm (u, v)) else 0) =
        if (e x).1 = u then ∑ v : Word b, wordHadamard b (e x).2 v * ψ (e.symm (u, v)) else 0 := by
    by_cases hu : (e x).1 = u <;> simp [hu]
  simp only [hFirst, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change (∑ y, wordHadamard b (e x).2 y * ψ (e.symm ((e x).1, y))) = _
  exact congrFun (wordHadamard_apply (fun y => ψ (e.symm ((e x).1, y)))) (e x).2

/-- Apply four possibly distinct local basis matrices, allowing arbitrary entangled inputs. -/
def measurementBank {n : ℕ} (A : Fin 4 → WMat n) : Matrix (Copies n) (Copies n) ℂ :=
  Matrix.of fun x y => ∏ j : Fin 4, A j (x j) (y j)

theorem measurementBank_mul {n : ℕ} (A B : Fin 4 → WMat n) :
    measurementBank A * measurementBank B = measurementBank (fun j => A j * B j) := by
  ext x z
  change (∑ y : Copies n, (∏ j : Fin 4, A j (x j) (y j)) * (∏ j : Fin 4, B j (y j) (z j))) =
    ∏ j : Fin 4, ∑ y, A j (x j) y * B j y (z j)
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private def copiesTuple (n : ℕ) : Word n × (Word n × (Word n × Word n)) ≃ Copies n where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

private theorem measurementBank_entry_expand {n : ℕ} (A : Fin 4 → WMat n)
    (ψ : Copies n → ℂ) (x : Copies n) :
    (measurementBank A *ᵥ ψ) x =
      ∑ y0, ∑ y1, ∑ y2, ∑ y3,
        (A 0 (x 0) y0 * A 1 (x 1) y1 * A 2 (x 2) y2 * A 3 (x 3) y3) * ψ ![y0, y1, y2, y3] := by
  change (∑ y, (∏ j : Fin 4, A j (x j) (y j)) * ψ y) = _
  rw [← Equiv.sum_comp (copiesTuple n) (fun y => (∏ j : Fin 4, A j (x j) (y j)) * ψ y)]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_four, copiesTuple]
  apply Finset.sum_congr rfl
  intro y0 _
  apply Finset.sum_congr rfl
  intro y1 _
  apply Finset.sum_congr rfl
  intro y2 _
  apply Finset.sum_congr rfl
  intro y3 _
  rfl

private theorem tuple_update_second_report {n : ℕ} (u : Word n) (r : Reports n) (y : Word n) :
    ![u, r 0, y, r 2] = Fin.cons u (Function.update r 1 y) := by
  funext j
  fin_cases j <;> simp [Function.update, Fin.isValue]
  rfl

private theorem tuple_cons_first {n : ℕ} (r : Reports n) (y : Word n) :
    ![y, r 0, r 1, r 2] = Fin.cons y r := by
  funext j
  fin_cases j <;> rfl

private theorem sum_fixed_if {α : Type*} [Fintype α] (p : Prop) [Decidable p] (f : α → ℂ) :
    (∑ x, if p then f x else 0) = if p then ∑ x, f x else 0 := by
  split <;> simp

theorem measurementBank_second_report {n : ℕ} (ψ : Copies n → ℂ)
    (u : Word n) (r : Reports n) :
    (measurementBank ![1, 1, wordHadamard n, 1] *ᵥ ψ) (Fin.cons u r) =
      binaryWalsh (fun y => ψ (Fin.cons u (Function.update r 1 y))) (r 1) := by
  rw [measurementBank_entry_expand]
  change (∑ y0, ∑ y1, ∑ y2, ∑ y3,
    (((1 : WMat n) u y0 * (1 : WMat n) (r 0) y1) * wordHadamard n (r 1) y2 *
      (1 : WMat n) (r 2) y3) * ψ ![y0, y1, y2, y3]) = _
  simp only [Matrix.one_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [sum_fixed_if]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, tuple_update_second_report]
  exact congrFun (wordHadamard_apply (fun y => ψ (Fin.cons u (Function.update r 1 y)))) (r 1)

private theorem measurementBank_survivor {n : ℕ} (A : WMat n) (ψ : Copies n → ℂ)
    (u : Word n) (r : Reports n) :
    (measurementBank ![A, 1, 1, 1] *ᵥ ψ) (Fin.cons u r) =
      (A *ᵥ (fun y => ψ (Fin.cons y r))) u := by
  rw [measurementBank_entry_expand]
  change (∑ y0, ∑ y1, ∑ y2, ∑ y3,
    (A u y0 * (1 : WMat n) (r 0) y1 * (1 : WMat n) (r 1) y2 *
      (1 : WMat n) (r 2) y3) * ψ ![y0, y1, y2, y3]) = _
  simp only [Matrix.one_apply, mul_ite, ite_mul, zero_mul, mul_zero, mul_one]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, tuple_cons_first]
  rfl

private def splitCopies {w a b : ℕ} (e : Word w ≃+ Word a × Word b) :
    Copies w ≃ Copies a × Copies b where
  toFun x := (fun j => (e (x j)).1, fun j => (e (x j)).2)
  invFun x := fun j => e.symm (x.1 j, x.2 j)
  left_inv x := by funext j; exact e.symm_apply_apply (x j)
  right_inv x := by
    apply Prod.ext
    · funext j
      exact congrArg Prod.fst (e.apply_symm_apply (x.1 j, x.2 j))
    · funext j
      exact congrArg Prod.snd (e.apply_symm_apply (x.1 j, x.2 j))

theorem measurementBank_basisRotate {w a b : ℕ} (e : Word w ≃+ Word a × Word b)
    (ψ : Copies w → ℂ) :
    measurementBank (fun _ => basisRotate e) *ᵥ ψ = mixedFourWalsh e ψ := by
  classical
  funext x
  let u : Copies a := fun j => (e (x j)).1
  let v : Copies b := fun j => (e (x j)).2
  change (∑ y : Copies w, (∏ j : Fin 4, basisRotate e (x j) (y j)) * ψ y) = _
  rw [← Equiv.sum_comp (splitCopies e).symm
    (fun y => (∏ j : Fin 4, basisRotate e (x j) (y j)) * ψ y)]
  change (∑ y : Copies a × Copies b,
    (∏ j : Fin 4, basisRotate e (x j) (e.symm (y.1 j, y.2 j))) *
      ψ (fun j => e.symm (y.1 j, y.2 j))) = _
  have hEntry (j : Fin 4) (p : Word a) (q : Word b) :
      basisRotate e (x j) (e.symm (p, q)) =
        if u j = p then wordHadamard b (v j) q else 0 := by
    unfold basisRotate
    simp only [Matrix.submatrix_apply, AddEquiv.apply_symm_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, u, v]
  have hAll (p : Copies a) : (∀ j : Fin 4, j ∈ Finset.univ → u j = p j) ↔ u = p :=
    ⟨fun h => funext fun j => h j (Finset.mem_univ _), fun h j _ => congrFun h j⟩
  have hSign (y : Copies b) :
      (∏ j : Fin 4, wordHadamard b (v j) (y j)) =
        plusTrapAmplitude b ^ 4 * PauliBinary.sign (∑ j : Fin 4, v j ⬝ᵥ y j) := by
    simp only [Fin.prod_univ_four, Fin.sum_univ_four, wordHadamard, Matrix.of_apply,
      PauliBinary.sign_add]
    ring
  simp only [hEntry, Finset.prod_ite_zero, hAll, hSign, ite_mul, zero_mul, Fintype.sum_prod_type]
  simp_rw [sum_fixed_if]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
  rfl

/-- The raw mixed-basis measurement bank for the paper's copies 2, 3, and 4.
The survivor is kept in its original physical basis. -/
noncomputable def mixedPhysicalMeasurement {w a b : ℕ} (e : Word w ≃+ Word a × Word b) :
    Matrix (Copies w) (Copies w) ℂ :=
  measurementBank ![1, basisRotate e, basisComplement e, basisRotate e]

private theorem mixedPhysicalMeasurement_frame {w a b : ℕ} (e : Word w ≃+ Word a × Word b)
    (hDot : ∀ x y, x ⬝ᵥ y = (e x).1 ⬝ᵥ (e y).1 + (e x).2 ⬝ᵥ (e y).2) :
    measurementBank ![basisRotate e, 1, 1, 1] * mixedPhysicalMeasurement e =
      measurementBank ![1, 1, wordHadamard w, 1] * measurementBank (fun _ => basisRotate e) := by
  unfold mixedPhysicalMeasurement
  rw [measurementBank_mul, measurementBank_mul]
  congr 1
  funext j
  fin_cases j <;> simp [wordHadamard_mul_basisRotate e hDot]

/-- Before any decoded check, the physically measured branch equals the common
Z/X/Z branch after rotating only the surviving coordinates. -/
theorem rawMixedMeasurement_frame {w a b : ℕ} (e : Word w ≃+ Word a × Word b)
    (hDot : ∀ x y, x ⬝ᵥ y = (e x).1 ⬝ᵥ (e y).1 + (e x).2 ⬝ᵥ (e y).2)
    (ψ : Copies w → ℂ) (r : Reports w) (u : Word w) :
    mixedSingleWalsh e (fun y => (mixedPhysicalMeasurement e *ᵥ ψ) (Fin.cons y r)) u =
      binaryWalsh (fun y => mixedFourWalsh e ψ (Fin.cons u (Function.update r 1 y))) (r 1) := by
  rw [← productSplit_word, ← measurementBank_survivor]
  rw [Matrix.mulVec_mulVec, mixedPhysicalMeasurement_frame e hDot, ← Matrix.mulVec_mulVec,
    measurementBank_basisRotate]
  exact measurementBank_second_report _ u r

theorem publicSplit_dot {w : ℕ} (pattern : Fin w → Bool) (x y : Word w) :
    x ⬝ᵥ y = (publicFrameSplit pattern x).1 ⬝ᵥ (publicFrameSplit pattern y).1 +
      (publicFrameSplit pattern x).2 ⬝ᵥ (publicFrameSplit pattern y).2 := by
  let q := Equiv.subtypeEquivRight (fun j : Fin w => show pattern j = true ↔ ¬ pattern j = false from
    ⟨fun h => by simp [h], fun h => by cases e : pattern j <;> simp_all⟩)
  let l := (Fintype.equivFin {j // pattern j = false}).symm
  let r := (Fintype.equivFin {j // pattern j = true}).symm.trans q
  let e := (l.sumCongr r).trans (Equiv.sumCompl (fun j => pattern j = false))
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun j => x j * y j), Fintype.sum_sum_type]
  rfl

private abbrev Block (v : ℕ) := 3 * 7 ^ v

/-- All strict slot checks on a decoded physical three-copy report. -/
def gadgetStrictAccept {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool) (r : Reports w) : Prop :=
  (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) false (gadgetSlotRead layout secret slot (r 0))) ∧
    (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) true (gadgetSlotRead layout secret slot (r 1))) ∧
    (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) false (gadgetSlotRead layout secret slot (r 2)))

/-- The original physical-basis measured branch, followed by all the actual
strict decoded slot acceptance tests. -/
noncomputable def acceptedGadgetPhysical {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (ψ : Copies w → ℂ) (r : Reports w) : Word w → ℂ :=
  open Classical in
  if gadgetStrictAccept layout secret targetH r then
    fun u => (mixedPhysicalMeasurement (publicFrameSplit (gadgetPublicPattern layout targetH)) *ᵥ ψ) (Fin.cons u r)
  else 0

/-- Exact physical accepted-branch equality, keeping every reported bit and
allowing arbitrary joint amplitudes across slots and copies. -/
theorem acceptedGadgetPhysical_frame {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (ψ : Copies w → ℂ) (r : Reports w) (u : Word w) :
    let e := publicFrameSplit (gadgetPublicPattern layout targetH)
    mixedSingleWalsh e (acceptedGadgetPhysical layout secret targetH ψ r) u =
      acceptedGadgetCommonFrame layout secret targetH (mixedFourWalsh e ψ) u r := by
  classical
  dsimp only
  unfold acceptedGadgetPhysical acceptedGadgetCommonFrame gadgetStrictAccept
  split
  · exact rawMixedMeasurement_frame _ (publicSplit_dot _) ψ r u
  · simp [mixedSingleWalsh, binaryWalsh]

end QSampVerif.Distillation
