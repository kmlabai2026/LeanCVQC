import Definitions.QSampVerif_PauliBinary
import Definitions.QSampVerif_SteaneConcatenation

/-!
# Positive-sign CSS stabilizers and their distance

A self-orthogonal binary check space gives a stabilizer whose elements have
normal form `X^u Z^w`. A Pauli commutes with this group if both binary labels
are in the dual, and it belongs to the group up to phase if both labels are
checks. The minimum logical Pauli weight then equals the minimum weight of a
dual word outside the check space.
-/

set_option autoImplicit false

namespace QSampVerif.CSS

open QAlgorithms QAlgorithms.Stabilizer PauliBinary
open scoped Matrix

private abbrev BinaryWord (n : ℕ) := Fin n → ZMod 2
private abbrev CheckSpace (n : ℕ) := Submodule (ZMod 2) (BinaryWord n)
private abbrev Operator (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev Unitary (n : ℕ) := Matrix.unitaryGroup (Qubits n) ℂ

private noncomputable def X {n : ℕ} (u : BinaryWord n) : Unitary n := toUnitary (xString u)
private noncomputable def Z {n : ℕ} (w : BinaryWord n) : Unitary n := toUnitary (zString w)

private lemma binary_matrix_ext {n : ℕ} {A B : Operator n}
    (h : ∀ y z : BinaryWord n, A (bitsOfZMod y) (bitsOfZMod z) = B (bitsOfZMod y) (bitsOfZMod z)) :
    A = B := by
  ext y z
  obtain ⟨a, rfl⟩ := (bitsEquiv n).surjective y
  obtain ⟨b, rfl⟩ := (bitsEquiv n).surjective z
  exact h a b

private lemma X_mul_X {n : ℕ} (u v : BinaryWord n) : X u * X v = X (u + v) := by
  apply Subtype.ext
  apply binary_matrix_ext
  intro y z
  change ((xString u).toMatrix * (xString v).toMatrix) _ _ = (xString (u + v)).toMatrix _ _
  simp [mul_entry, matrix_entry, add_assoc, add_comm u v]

private lemma Z_mul_Z {n : ℕ} (u v : BinaryWord n) : Z u * Z v = Z (u + v) := by
  apply Subtype.ext
  apply binary_matrix_ext
  intro y z
  change ((zString u).toMatrix * (zString v).toMatrix) _ _ = (zString (u + v)).toMatrix _ _
  simp [mul_entry, matrix_entry]

@[simp] private lemma X_zero {n : ℕ} : X (0 : BinaryWord n) = 1 := by
  have h := X_mul_X (0 : BinaryWord n) 0
  simp only [zero_add] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

@[simp] private lemma Z_zero {n : ℕ} : Z (0 : BinaryWord n) = 1 := by
  have h := Z_mul_Z (0 : BinaryWord n) 0
  simp only [zero_add] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

private lemma X_Z_commute {n : ℕ} {u w : BinaryWord n} (h : w ⬝ᵥ u = 0) :
    X u * Z w = Z w * X u := by
  apply Subtype.ext
  exact (commute_zString_iff (xString u) w).2 (by simpa using h)

private lemma word_double {n : ℕ} (w : BinaryWord n) : w + w = 0 := by
  have hb : ∀ b : ZMod 2, b + b = 0 := by decide
  exact funext fun i => hb (w i)

private lemma mul_XZ {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C)
    {u w u' w' : BinaryWord n} (hw : w ∈ C) (hu' : u' ∈ C) :
    (X u * Z w) * (X u' * Z w') = X (u + u') * Z (w + w') := by
  have h : w ⬝ᵥ u' = 0 := hC hu' w hw
  calc
    (X u * Z w) * (X u' * Z w') = X u * (Z w * X u') * Z w' := by simp [mul_assoc]
    _ = X u * (X u' * Z w) * Z w' := by rw [← X_Z_commute h]
    _ = (X u * X u') * (Z w * Z w') := by simp [mul_assoc]
    _ = X (u + u') * Z (w + w') := by rw [X_mul_X, Z_mul_Z]

private def cssWordSubgroup {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) :
    Subgroup (Unitary n) where
  carrier := {U | ∃ u ∈ C, ∃ w ∈ C, U = X u * Z w}
  one_mem' := by
    exact ⟨0, C.zero_mem, 0, C.zero_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, w, hw, rfl⟩ ⟨u', hu', w', hw', rfl⟩
    exact ⟨u + u', C.add_mem hu hu', w + w', C.add_mem hw hw', mul_XZ C hC hw hu'⟩
  inv_mem' := by
    rintro _ ⟨u, hu, w, hw, rfl⟩
    refine ⟨u, hu, w, hw, inv_eq_of_mul_eq_one_right ?_⟩
    rw [mul_XZ C hC hw hu, word_double, word_double]
    simp

private lemma X_mem_css {n : ℕ} {C : CheckSpace n} {u : BinaryWord n} (hu : u ∈ C) :
    X u ∈ cssGroup C C := Subgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩)

private lemma Z_mem_css {n : ℕ} {C : CheckSpace n} {w : BinaryWord n} (hw : w ∈ C) :
    Z w ∈ cssGroup C C := Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩)

private lemma css_eq_wordSubgroup {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) :
    cssGroup C C = cssWordSubgroup C hC := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).2
    intro U hU
    rcases hU with ⟨u, hu, hU⟩ | ⟨w, hw, hU⟩
    · have he : U = X u := Subtype.ext hU
      exact ⟨u, hu, 0, C.zero_mem, by simpa using he⟩
    · have he : U = Z w := Subtype.ext hU
      exact ⟨0, C.zero_mem, w, hw, by simpa using he⟩
  · rintro _ ⟨u, hu, w, hw, rfl⟩
    exact (cssGroup C C).mul_mem (X_mem_css hu) (Z_mem_css hw)

private lemma xz_entry {n : ℕ} (u w y z : BinaryWord n) :
    ((X u * Z w : Unitary n) : Operator n) (bitsOfZMod y) (bitsOfZMod z) =
      if y = z + u then sign (w ⬝ᵥ z) else 0 := by
  change ((xString u).toMatrix * (zString w).toMatrix) _ _ = _
  simp [mul_entry]

/-- Identical self-orthogonal binary check spaces give a positive-sign CSS stabilizer group. -/
lemma isStabilizerGroup {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) :
    IsStabilizerGroup (cssGroup C C) := by
  rw [css_eq_wordSubgroup C hC]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, w, hw, rfl⟩
    exact (pauliGroup n).mul_mem (toUnitary_mem_pauliGroup _) (toUnitary_mem_pauliGroup _)
  · rintro _ ⟨u, hu, w, hw, rfl⟩ _ ⟨u', hu', w', hw', rfl⟩
    rw [mul_XZ C hC hw hu', mul_XZ C hC hw' hu, add_comm u' u, add_comm w' w]
  · rintro _ ⟨u, hu, w, hw, rfl⟩ hNeg
    have h := congrArg (fun M : Operator n => M (bitsOfZMod (0 : BinaryWord n))
      (bitsOfZMod (0 : BinaryWord n))) hNeg
    simp only [xz_entry, zero_add, dotProduct_zero, sign_zero, Matrix.neg_apply, Matrix.one_apply,
      if_true] at h
    split_ifs at h <;> norm_num at h

/-- A Pauli commutes with both sets of CSS checks exactly when both binary words lie in the dual. -/
lemma mem_css_centralizer_iff {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) (P : PauliString n) :
    toUnitary P ∈ pauliCentralizer (cssGroup C C) ↔ xWord P ∈ binDual C ∧ zWord P ∈ binDual C := by
  constructor
  · intro h
    have hc : toUnitary P ∈ Subgroup.centralizer (cssGroup C C : Set (Unitary n)) := h.2
    refine ⟨?_, ?_⟩
    · intro w hw
      have hZ := (Subgroup.mem_centralizer_iff.1 hc) (Z w) (Z_mem_css hw)
      exact (commute_zString_iff P w).1 (congrArg Subtype.val hZ.symm)
    · intro u hu
      have hX := (Subgroup.mem_centralizer_iff.1 hc) (X u) (X_mem_css hu)
      exact (dotProduct_comm _ _).trans ((commute_xString_iff P u).1 (congrArg Subtype.val hX.symm))
  · rintro ⟨hx, hz⟩
    refine ⟨toUnitary_mem_pauliGroup P, Subgroup.mem_centralizer_iff.2 ?_⟩
    intro U hU
    change U ∈ cssGroup C C at hU
    rw [css_eq_wordSubgroup C hC] at hU
    obtain ⟨u, hu, w, hw, rfl⟩ := hU
    have hX : X u * toUnitary P = toUnitary P * X u := by
      apply Subtype.ext
      exact ((commute_xString_iff P u).2 ((dotProduct_comm _ _).trans (hz u hu))).symm
    have hZ : Z w * toUnitary P = toUnitary P * Z w := by
      apply Subtype.ext
      exact ((commute_zString_iff P w).2 (hx w hw)).symm
    calc
      (X u * Z w) * toUnitary P = X u * (Z w * toUnitary P) := mul_assoc ..
      _ = X u * (toUnitary P * Z w) := by rw [hZ]
      _ = (X u * toUnitary P) * Z w := (mul_assoc ..).symm
      _ = toUnitary P * (X u * Z w) := by rw [hX, mul_assoc]

private lemma scalar_is_phase {n : ℕ} (P : PauliString n) :
    ∃ c : ZMod 4, scalar P = Complex.I ^ c.val := by
  let exponents (i : Fin n) : ℕ := if P.ops i = .Y then 1 else 0
  let k := P.phase.val + ∑ i, exponents i
  refine ⟨(k : ZMod 4), ?_⟩
  have h0 : P.toMatrix (bitsOfZMod (xWord P)) (bitsOfZMod 0) = scalar P := by
    simp [matrix_entry]
  rw [← h0]
  have hLocal (p : Pauli) : p.mat (decide (xBit p = 1)) false =
      Complex.I ^ (if p = .Y then (1 : ℕ) else 0) := by
    cases p <;> simp [xBit, Pauli.mat, pauliX, pauliY, pauliZ, Matrix.one_apply]
  change Complex.I ^ P.phase.val * ∏ i, (P.ops i).mat (decide (xBit (P.ops i) = 1)) false = _
  simp_rw [hLocal]
  rw [show (∏ i, Complex.I ^ (if P.ops i = .Y then (1 : ℕ) else 0)) =
    Complex.I ^ ∑ i, exponents i from Finset.prod_pow_eq_pow_sum _ _ _, ← pow_add]
  exact (Complex.I_pow_eq_pow_mod k).trans (by rw [ZMod.val_natCast])

private lemma matrix_eq_scalar_XZ {n : ℕ} (P : PauliString n) :
    P.toMatrix = scalar P • ((X (xWord P) * Z (zWord P) : Unitary n) : Operator n) := by
  apply binary_matrix_ext
  intro y z
  simp only [matrix_entry, Matrix.smul_apply, smul_eq_mul, xz_entry]
  split_ifs <;> simp

private def binaryPauli {n : ℕ} (u w : BinaryWord n) : PauliString n :=
  ⟨0, fun i => pauliOfBits (decide (u i = 1)) (decide (w i = 1))⟩

private lemma binaryPauli_words {n : ℕ} (u w : BinaryWord n) :
    xWord (binaryPauli u w) = u ∧ zWord (binaryPauli u w) = w := by
  have bits (b : ZMod 2) : b = 0 ∨ b = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) b
  constructor <;> funext i <;> rcases bits (u i) with h | h <;> rcases bits (w i) with h' | h' <;>
    simp [xWord, zWord, binaryPauli, pauliOfBits, xBit, zBit, h, h']

/-- A CSS stabilizer contains a Pauli up to phase exactly when both binary words are checks. -/
lemma mem_css_phaseMultiples_iff {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) (P : PauliString n) :
    toUnitary P ∈ phaseMultiples (cssGroup C C) ↔ xWord P ∈ C ∧ zWord P ∈ C := by
  constructor
  · rintro ⟨c, U, hU, h⟩
    rw [css_eq_wordSubgroup C hC] at hU
    obtain ⟨u, hu, w, hw, rfl⟩ := hU
    let Q := binaryPauli u w
    obtain ⟨hx, hz⟩ := binaryPauli_words u w
    have hMulti : P.toMatrix = (Complex.I ^ c.val * (scalar Q)⁻¹) • Q.toMatrix := by
      change P.toMatrix = Complex.I ^ c.val • ((X u * Z w : Unitary n) : Operator n) at h
      rw [h, matrix_eq_scalar_XZ Q, show xWord Q = u from hx, show zWord Q = w from hz,
        smul_smul, mul_assoc, inv_mul_cancel₀ (scalar_ne_zero Q), mul_one]
    obtain ⟨hxu, hzw⟩ := words_eq_of_phase_multiple hMulti
    exact ⟨(hxu.trans hx).symm ▸ hu, (hzw.trans hz).symm ▸ hw⟩
  · rintro ⟨hx, hz⟩
    obtain ⟨c, hc⟩ := scalar_is_phase P
    exact ⟨c, X (xWord P) * Z (zWord P), (cssGroup C C).mul_mem (X_mem_css hx) (Z_mem_css hz),
      (matrix_eq_scalar_XZ P).trans (by rw [hc])⟩

private lemma binaryWeight_le_pauli {n : ℕ} (P : PauliString n) :
    Steane.binaryWeight (xWord P) ≤ P.weight ∧ Steane.binaryWeight (zWord P) ≤ P.weight := by
  rw [weight_eq_binary_support]
  constructor <;> apply Finset.card_le_card <;> intro i hi
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, Or.inl hi.2⟩
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, Or.inr hi.2⟩

/-- The Pauli distance is the minimum weight of a binary dual word outside the checks. -/
lemma isLeast_cssDistance {n d : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C)
    (hd : IsLeast {w | ∃ x ∈ binDual C, x ∉ C ∧ Steane.binaryWeight x = w} d) :
    IsLeast (codeDistanceSet (cssGroup C C)) d := by
  constructor
  · obtain ⟨x, hDual, hNot, hWeight⟩ := hd.1
    refine ⟨xString x, ⟨toUnitary (xString x), ?_, rfl⟩, ?_, ?_⟩
    · rw [mem_css_centralizer_iff C hC]
      simpa using hDual
    · intro U hU hEq
      have he : U = toUnitary (xString x) := Subtype.ext hEq
      rw [he, mem_css_phaseMultiples_iff C hC] at hU
      exact hNot (by simpa using hU.1)
    · rw [weight_eq_binary_support, xWord_xString, zWord_xString]
      simpa [Steane.binaryWeight] using hWeight
  · rintro w ⟨P, ⟨U, hU, hEq⟩, hNot, rfl⟩
    have he : U = toUnitary P := Subtype.ext hEq
    rw [he, mem_css_centralizer_iff C hC] at hU
    have hOutside : ¬(xWord P ∈ C ∧ zWord P ∈ C) := by
      intro h
      exact hNot (toUnitary P) ((mem_css_phaseMultiples_iff C hC P).2 h) rfl
    by_cases hx : xWord P ∈ C
    · have hz : zWord P ∉ C := fun h => hOutside ⟨hx, h⟩
      exact (hd.2 ⟨zWord P, hU.2, hz, rfl⟩).trans (binaryWeight_le_pauli P).2
    · exact (hd.2 ⟨xWord P, hU.1, hx, rfl⟩).trans (binaryWeight_le_pauli P).1

/-- The binary check spaces of concatenated Steane codes define stabilizer groups. -/
lemma steane_isStabilizerGroup (v : ℕ) :
    IsStabilizerGroup (cssGroup (Steane.checks v) (Steane.checks v)) :=
  isStabilizerGroup _ (Steane.checks_le_binDual v)

/-- The concatenated Steane CSS group has Pauli distance exactly `3 ^ v`. -/
lemma steane_distance (v : ℕ) :
    IsLeast (codeDistanceSet (cssGroup (Steane.checks v) (Steane.checks v))) (3 ^ v) :=
  isLeast_cssDistance _ (Steane.checks_le_binDual v) (Steane.logical_binary_distance v)

end QSampVerif.CSS
