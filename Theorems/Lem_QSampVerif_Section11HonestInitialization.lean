import Theorems.Lem_QSampVerif_GadgetHonestCiphertext
import Theorems.Lem_QSampVerif_DistillationTrapTree
import Theorems.Lem_QSampVerif_RealCopyBrickworkVertical

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms Distillation
open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Block (v : ℕ) := 3 * 7 ^ v
private abbrev Key (n : ℕ) := Word n × Word n

/-- One ideal bank branch, retaining every individual raw report. The index
may contain ordinary roots and gadget roots with different register types. -/
noncomputable def bankBranch {I : Type*} [Fintype I] {R A : I → Type*}
    (branch : ∀ i, R i → A i → ℂ) (raw : ∀ i, R i) (x : ∀ i, A i) : ℂ :=
  ∏ i, branch i (raw i) (x i)

/-- Disjoint honest resource trees compose by tensor product, with the original
root pad and private gadget order permitted in each factor. -/
theorem honestBank_dyad {I : Type*} [Fintype I] [DecidableEq I] {R A : I → Type*} [∀ i, Fintype (R i)]
    (branch : ∀ i, R i → A i → ℂ) (ideal : ∀ i, A i → ℂ)
    (h : ∀ i x y, (∑ raw, branch i raw x * star (branch i raw y)) = ideal i x * star (ideal i y))
    (x y : ∀ i, A i) :
    (∑ raw, bankBranch branch raw x * star (bankBranch branch raw y)) =
      (∏ i, ideal i (x i)) * star (∏ i, ideal i (y i)) := by
  simp only [bankBranch, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i raw => branch i raw (x i) * star (branch i raw (y i)))).symm.trans
    (Finset.prod_congr rfl fun i _ => h i (x i) (y i))

/-- Every branch of a bank keeps its original raw outcome. The total accepted
mass is one when every independent honest resource trial has total mass one. -/
theorem honestBank_mass {I : Type*} [Fintype I] [DecidableEq I] {R A : I → Type*}
    [∀ i, Fintype (R i)] [∀ i, Fintype (A i)] (branch : ∀ i, R i → A i → ℂ)
    (h : ∀ i, (∑ raw, ∑ x, ‖branch i raw x‖ ^ 2) = 1) :
    (∑ raw, ∑ x, ‖bankBranch branch raw x‖ ^ 2) = 1 := by
  simp only [bankBranch, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ i, ∑ raw, ∑ x, ‖branch i raw x‖ ^ 2 := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun raw _ => ?_
      exact (Fintype.prod_sum (fun i x => ‖branch i (raw i) x‖ ^ 2)).symm
    _ = _ := by simp only [h, Finset.prod_const_one]

/-- Reorder the ordinary resource bank into used roots and remaining roots,
preserving the verifier's actual injective assignment. -/
noncomputable def selectedBankSplit {rows bank : ℕ} (choose : Fin rows ↪ Fin bank) :
    Fin rows ⊕ {j : Fin bank // j ∉ Set.range choose} ≃ Fin bank :=
  ((Equiv.ofInjective choose choose.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl fun j => j ∈ Set.range choose)

@[simp] theorem selectedBankSplit_chosen {rows bank : ℕ} (choose : Fin rows ↪ Fin bank) (i : Fin rows) :
    selectedBankSplit choose (.inl i) = choose i := rfl

@[simp] theorem selectedBankSplit_remaining {rows bank : ℕ} (choose : Fin rows ↪ Fin bank)
    (j : {j : Fin bank // j ∉ Set.range choose}) :
    selectedBankSplit choose (.inr j) = j.1 := rfl

theorem selectedBank_factor {rows bank : ℕ} (choose : Fin rows ↪ Fin bank) {A : Type*}
    (root : Fin bank → A → ℂ) (kept : Fin rows → A)
    (rest : {j : Fin bank // j ∉ Set.range choose} → A) :
    (∏ j, root j (Sum.elim kept rest ((selectedBankSplit choose).symm j))) =
      (∏ i, root (choose i) (kept i)) * (∏ j, root j.1 (rest j)) := by
  classical
  rw [← Equiv.prod_comp (selectedBankSplit choose)]
  simp [Fintype.prod_sum_type]

/-- Tracing unassigned roots and all other disjoint resource states leaves the
original selected root dyad on the ordered computation/work register. -/
theorem honestBank_select {rows bank : ℕ} (choose : Fin rows ↪ Fin bank)
    {A T : Type*} [Fintype A] [Fintype T] (ideal : Fin bank → A → ℂ) (other : T → ℂ)
    (hOrd : ∀ j, (∑ x, ‖ideal j x‖ ^ 2) = 1) (hOther : (∑ q, ‖other q‖ ^ 2) = 1)
    (x y : Fin rows → A) :
    let kept := fun x : Fin rows → A => ∏ i, ideal (choose i) (x i)
    let remaining := fun z : {j : Fin bank // j ∉ Set.range choose} → A => ∏ j, ideal j.1 (z j)
    let full := fun x z q => kept x * remaining z * other q
    (∑ z, ∑ q, full x z q * star (full y z q)) = kept x * star (kept y) := by
  dsimp only
  let k := fun x : Fin rows → A => ∏ i, ideal (choose i) (x i)
  let rem := fun z : {j : Fin bank // j ∉ Set.range choose} → A => ∏ j, ideal j.1 (z j)
  have hRem : (∑ z, ‖rem z‖ ^ 2) = 1 := by
    simp only [rem, norm_prod, ← Finset.prod_pow]
    exact (Fintype.prod_sum (fun (j : {j : Fin bank // j ∉ Set.range choose}) z => ‖ideal j.1 z‖ ^ 2)).symm.trans
      (by simp only [hOrd, Finset.prod_const_one])
  have hConj (a : ℂ) : a * star a = (‖a‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hFactor (z : {j : Fin bank // j ∉ Set.range choose} → A) (q : T) :
      (k x * rem z * other q) * star (k y * rem z * other q) =
        (k x * star (k y)) * ((‖rem z‖ ^ 2 : ℝ) * (‖other q‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hConj (rem z), ← hConj (other q), star_mul, star_mul]
    ac_rfl
  change (∑ z, ∑ q, (k x * rem z * other q) * star (k y * rem z * other q)) = _
  simp only [hFactor]
  simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum, hOther, Complex.ofReal_one, mul_one]
  rw [← Complex.ofReal_sum, hRem, Complex.ofReal_one, mul_one]

/-- Lift the exact trap pad to the exponents used by the native raw-report
adapter. This is the gate identity `T^4 = Z` on each physical row. -/
def liftTrapPadExponent (x z : ZMod 2) : RealCopyWireKey := (x, 4 * (z.val : ZMod 8))

private theorem realCopyWirePad_lift (x z : ZMod 2) :
    realCopyWirePad (liftTrapPadExponent x z) = pauliX ^ x.val * pauliZ ^ z.val := by
  obtain hz | hz := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z
  · subst z
    simp [liftTrapPadExponent, realCopyWirePad, padXT]
  · subst z
    have h : (4 * ((1 : ℕ) : ZMod 8)).val = 4 := by decide
    simp only [liftTrapPadExponent, realCopyWirePad, padXT, ZMod.val_one, h, gateT_pow_four_eq_pauliZ, pow_one]

private theorem binary_zmod_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a

private theorem realCopyWirePad_lift_entry (a z u y : ZMod 2) :
    realCopyWirePad (liftTrapPadExponent a z) (decide (u = 1)) (decide (y = 1)) =
      if y = u + a then PauliBinary.sign (z * y) else 0 := by
  rw [realCopyWirePad_lift]
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  obtain rfl | rfl := binary_zmod_cases a <;>
    obtain rfl | rfl := binary_zmod_cases z <;>
    obtain rfl | rfl := binary_zmod_cases u <;>
    obtain rfl | rfl := binary_zmod_cases y <;>
    simp [h, pauliX, pauliZ, ZMod.val_one, Matrix.mul_apply]

/-- The chart locates the physical wires of every designated authenticated
block inside the existing public computational and work rows. -/
def trapBankRowChart {v rows physical : ℕ}
    (locate : Fin rows × Fin (Block v) ≃ Fin physical) :
    Qubits physical ≃ (Fin rows → Word (Block v)) where
  toFun x i j := (PauliBinary.bitsEquiv physical).symm x (locate (i,j))
  invFun x := PauliBinary.bitsEquiv physical (fun j => x (locate.symm j).1 (locate.symm j).2)
  left_inv x := by simp only [Prod.eta, Equiv.apply_symm_apply]
  right_inv x := by
    funext i j
    simp only [Equiv.symm_apply_apply]

/-- Unflatten the selected root masks in the same physical row chart. -/
def selectedTrapRowKey {v rows physical bank : ℕ} (locate : Fin rows × Fin (Block v) ≃ Fin physical)
    (choose : Fin rows ↪ Fin bank) (keys : Fin bank → Key (Block v)) : Fin physical → RealCopyWireKey :=
  fun j => let k := locate.symm j
    liftTrapPadExponent ((keys (choose k.1)).1 k.2) ((keys (choose k.1)).2 k.2)

private theorem binaryPhase_prod {n : ℕ} (z y : Word n) :
    PauliBinary.sign (z ⬝ᵥ y) = ∏ i, PauliBinary.sign (z i * y i) := by
  unfold dotProduct
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, PauliBinary.sign_add, ih]

private theorem maskedBitProduct {n : ℕ} (k : Key n) (u y : Word n) :
    (∏ j, if y j = u j + k.1 j then PauliBinary.sign (k.2 j * y j) else 0) =
      wordPadMatrix k u y := by
  rw [wordPadMatrix_entry]
  by_cases h : y = u + k.1
  · rw [if_pos h, binaryPhase_prod]
    exact Finset.prod_congr rfl (fun j _ => if_pos (congrFun h j))
  · rw [if_neg h]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- The concrete selected trap-block pads and the per-row pad of the raw-report
adapter are the same physical matrix, also on entangled inputs. -/
theorem selectedTrapRowKey_matrix {v rows physical bank : ℕ}
    (locate : Fin rows × Fin (Block v) ≃ Fin physical) (choose : Fin rows ↪ Fin bank)
    (keys : Fin bank → Key (Block v)) :
    let chart := trapBankRowChart locate
    realCopyRowPad (selectedTrapRowKey locate choose keys) =
      (rowTensor (fun i => wordPadMatrix (keys (choose i)))).submatrix chart chart := by
  dsimp only
  let chart := trapBankRowChart locate
  let ks := selectedTrapRowKey locate choose keys
  ext u y
  change (∏ j, realCopyWirePad (ks j) (u j) (y j)) =
    ∏ i, wordPadMatrix (keys (choose i)) (chart u i) (chart y i)
  rw [← Equiv.prod_comp locate (fun j => realCopyWirePad (ks j) (u j) (y j)), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have hChart (s : Qubits physical) (j : Fin (Block v)) :
      decide (chart s i j = 1) = s (locate (i,j)) := by
    exact congrFun ((PauliBinary.bitsEquiv physical).apply_symm_apply s) (locate (i,j))
  simp only [ks, selectedTrapRowKey, Equiv.symm_apply_apply, ← hChart u, ← hChart y,
    realCopyWirePad_lift_entry]
  exact maskedBitProduct (keys (choose i)) (chart u i) (chart y i)

/-- The plaintext state of the selected initialized data, work, and spare
blocks, expressed in the adapter's physical row chart. -/
noncomputable def selectedTrapZeroInput {v rows physical : ℕ}
    (locate : Fin rows × Fin (Block v) ≃ Fin physical) (π : Equiv.Perm (Fin (Block v))) :
    Qubits physical → ℂ :=
  fun x => ∏ i, trapZeroPlaintextAmplitudes v π (trapBankRowChart locate x i)

/-- The original selected root ciphertexts are exactly the initialized
plaintext tensor with the adapter's lifted, physically ordered row pad. -/
theorem selectedTrapZeroInput_ciphertext {v rows physical bank : ℕ}
    (locate : Fin rows × Fin (Block v) ≃ Fin physical) (choose : Fin rows ↪ Fin bank)
    (π : Equiv.Perm (Fin (Block v))) (keys : Fin bank → Key (Block v)) (x : Qubits physical) :
    (realCopyRowPad (selectedTrapRowKey locate choose keys) *ᵥ selectedTrapZeroInput locate π) x =
      ∏ i, (wordPadMatrix (keys (choose i)) *ᵥ trapZeroPlaintextAmplitudes v π) (trapBankRowChart locate x i) := by
  rw [selectedTrapRowKey_matrix]
  let chart := trapBankRowChart locate
  let state := trapZeroPlaintextAmplitudes v π
  change (∑ y : Qubits physical, (∏ i, wordPadMatrix (keys (choose i)) (chart x i) (chart y i)) *
    (∏ i, state (chart y i))) = _
  simp only [← Finset.prod_mul_distrib]
  let f := fun y : Fin rows → Word (Block v) =>
    ∏ i, wordPadMatrix (keys (choose i)) (chart x i) (y i) * state (y i)
  change (∑ y, f (chart y)) = _
  rw [Equiv.sum_comp chart f]
  exact (Fintype.prod_sum (fun i y => wordPadMatrix (keys (choose i)) (chart x i) y * state y)).symm

end QSampVerif
