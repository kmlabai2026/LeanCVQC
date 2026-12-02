import Definitions.QSampVerif_PauliBinary

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Stabilizer PauliBinary
open scoped Matrix Kronecker

private abbrev Word (n : ℕ) := Fin n → ZMod 2

private theorem word_add_self {n : ℕ} (a : Word n) : a + a = 0 := by
  funext i
  exact (CharTwo.add_eq_zero).mpr (rfl : a i = a i)

private theorem word_eq_add_iff {n : ℕ} (p q x : Word n) : p = q + x ↔ q = p + x := by
  constructor <;> intro h <;> rw [h, add_assoc, word_add_self, add_zero]

private theorem sign_real (a : ZMod 2) : star (sign a) = sign a := by
  by_cases ha : a = 0 <;> simp [sign, ha]

private theorem sum_sign_pairing {n : ℕ} (u : Word n) :
    (∑ z : Word n, sign (z ⬝ᵥ u)) = if u = 0 then (Fintype.card (Word n) : ℂ) else 0 := by
  by_cases h : u = 0
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hi' : u i = 1 := by
      have hBit (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
      exact (hBit (u i)).resolve_left hi
    let unit : Word n := Pi.single i 1
    have hSign (z : Word n) : sign ((z + unit) ⬝ᵥ u) = -sign (z ⬝ᵥ u) := by
      rw [add_dotProduct, sign_add]
      simp [unit, single_dotProduct, hi']
    have hShift := Equiv.sum_comp (Equiv.addRight unit) (fun z : Word n => sign (z ⬝ᵥ u))
    change (∑ z : Word n, sign ((z + unit) ⬝ᵥ u)) = _ at hShift
    simp_rw [hSign, Finset.sum_neg_distrib] at hShift
    linear_combination -(1 / 2 : ℂ) * hShift

/-- The phase-free pad on the data register, using binary computational-basis indices. -/
def binaryPad {n : ℕ} (x z : Word n) : Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun p q => if q = p + x then sign (z ⬝ᵥ q) else 0

/-- Relabeling the data basis identifies the binary pad with the original Pauli matrices. -/
theorem binaryPad_entry {n : ℕ} (x z p q : Word n) :
    binaryPad x z p q = ((xString x).toMatrix * (zString z).toMatrix)
      (bitsOfZMod p) (bitsOfZMod q) := by
  simp only [binaryPad, Matrix.of_apply, mul_entry, xWord_xString, xWord_zString,
    zWord_xString, zWord_zString, scalar_xString, scalar_zString, add_zero, zero_add,
    zero_dotProduct, one_mul]
  simp only [word_eq_add_iff p q x]

private theorem pad_ref_entry {n : ℕ} {R : Type*} [DecidableEq R] (x z p q : Word n) (u v : R) :
    (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) (p, u) (q, v) =
      if (q, v) = (p + x, u) then sign (z ⬝ᵥ q) else 0 := by
  rw [Matrix.kronecker_apply]
  by_cases h : u = v
  · subst v
    simp [binaryPad, Prod.ext_iff]
  · simp [binaryPad, Prod.ext_iff, h, Ne.symm h]

private theorem conjugation_entry {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (x z p q : Word n) (u v : R) (ρ : Matrix (Word n × R) (Word n × R) ℂ) :
    ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ)
      (p, u) (q, v) = sign (z ⬝ᵥ (p + q)) * ρ (p + x, u) (q + x, v) := by
  let P := binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)
  change (P * ρ * Pᴴ) (p, u) (q, v) = _
  have hP (a b : Word n) (i j : R) : P (a, i) (b, j) =
      if (b, j) = (a + x, i) then sign (z ⬝ᵥ b) else 0 := pad_ref_entry x z a b i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (q + x, v)]
  · rw [Matrix.conjTranspose_apply, hP, if_pos rfl, sign_real, Matrix.mul_apply,
      Finset.sum_eq_single (p + x, u)]
    · rw [hP, if_pos rfl]
      have hWord : p + x + (q + x) = p + q := by
        calc
          _ = p + q + (x + x) := by abel
          _ = _ := by rw [word_add_self, add_zero]
      have hSign : sign (z ⬝ᵥ (p + x)) * sign (z ⬝ᵥ (q + x)) = sign (z ⬝ᵥ (p + q)) := by
        rw [← sign_add, ← dotProduct_add, hWord]
      rw [mul_right_comm, hSign]
    · rintro ⟨a, i⟩ _ h
      rw [hP, if_neg h, zero_mul]
    · simp
  · rintro ⟨a, i⟩ _ h
    rw [Matrix.conjTranspose_apply, hP, if_neg h, star_zero, mul_zero]
  · simp

/-- A uniformly random Pauli one-time pad makes the data register maximally mixed and
independent of the reference, with the reference's partial trace preserved. The identity is
linear and applies to arbitrary input operators, including off-diagonal cross operators. -/
theorem pauli_one_time_pad_secrecy {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Matrix (Word n × R) (Word n × R) ℂ) :
    (1 / (Fintype.card (Word n) : ℂ) ^ 2) • (∑ x : Word n, ∑ z : Word n,
      (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      Matrix.of fun p q => if p.1 = q.1 then
        (1 / (Fintype.card (Word n) : ℂ)) * ∑ a : Word n, ρ (a, p.2) (a, q.2) else 0 := by
  ext ⟨p, u⟩ ⟨q, v⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.of_apply]
  simp_rw [conjugation_entry, ← Finset.sum_mul, sum_sign_pairing]
  have hSame : p + q = 0 ↔ p = q := by
    refine ⟨fun h => funext fun i => CharTwo.add_eq_zero.mp (congrFun h i), ?_⟩
    rintro rfl
    exact word_add_self _
  simp only [hSame]
  split_ifs with h
  · subst q
    simp_rw [← Finset.mul_sum]
    have hReindex : (∑ a : Word n, ρ (p + a, u) (p + a, v)) = ∑ a : Word n, ρ (a, u) (a, v) :=
      Equiv.sum_comp (Equiv.addLeft p) (fun a : Word n => ρ (a, u) (a, v))
    rw [hReindex]
    have hCard : (Fintype.card (Word n) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  · simp

end QSampVerif
