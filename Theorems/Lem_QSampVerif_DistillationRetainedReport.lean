import Theorems.Lem_QSampVerif_DistillationHadamardFrame
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms
open scoped Matrix

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Masks (m : ℕ) := Word m × Word m

private theorem word_add_self {m : ℕ} (x : Word m) : x + x = 0 := by
  funext j
  exact (by decide : ∀ c : ZMod 2, c + c = 0) (x j)

private theorem add_eq_zero_iff {m : ℕ} (x y : Word m) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (fun z : Word m => z + y) h
    rwa [add_assoc, word_add_self, add_zero, zero_add] at h'
  · rintro rfl
    exact word_add_self _

private theorem star_sign (t : ZMod 2) : star (PauliBinary.sign t) = PauliBinary.sign t := by
  obtain h | h := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) t
  all_goals simp [h]

private theorem sign_mul_self (t : ZMod 2) : PauliBinary.sign t * PauliBinary.sign t = 1 := by
  obtain h | h := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) t
  all_goals simp [h]

/-- Commutation character of a measured-register Pauli against the consumed pad. -/
def padCharacter {m : ℕ} (q pad : Masks m) : ℂ :=
  PauliBinary.sign (q.2 ⬝ᵥ pad.1 + q.1 ⬝ᵥ pad.2)

private theorem padCharacter_orthogonal {m : ℕ} (q r : Masks m) :
    (∑ p : Masks m, padCharacter q p * star (padCharacter r p)) =
      if q = r then (Fintype.card (Masks m) : ℂ) else 0 := by
  classical
  have hEntry (p : Masks m) : padCharacter q p * star (padCharacter r p) =
      PauliBinary.sign ((q.2 + r.2) ⬝ᵥ p.1) * PauliBinary.sign ((q.1 + r.1) ⬝ᵥ p.2) := by
    unfold padCharacter
    rw [star_sign, ← PauliBinary.sign_add, ← PauliBinary.sign_add, add_dotProduct, add_dotProduct]
    congr 1
    abel
  simp_rw [hEntry]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_character_all_words, add_eq_zero_iff,
    Fintype.card_prod, Nat.cast_mul, Prod.ext_iff]
  by_cases h₁ : q.1 = r.1 <;> by_cases h₂ : q.2 = r.2 <;> simp [h₁, h₂]

/-- Expand a measured-register map in binary Paulis, leaving the surviving system and
the prover's retained records in the coefficient matrices. -/
def measuredPauliExpansion {m : ℕ} {A B : Type*} (R : Masks m → Matrix B A ℂ) :
    Matrix (Word m × B) (Word m × A) ℂ :=
  Matrix.of fun y x => ∑ q : Masks m,
    if x.1 = y.1 + q.1 then PauliBinary.sign (q.2 ⬝ᵥ x.1) * R q y.2 x.2 else 0

/-- Extract the raw report consistent with a fixed decoded outcome and the consumed pad.
All output indices of `M`, including the prover's retained report, are kept. -/
def retainedPaddedBranch {m : ℕ} {A B : Type*} (M : Matrix (Word m × B) (Word m × A) ℂ)
    (y : Word m) (pad : Masks m) : Matrix B (Word m × A) ℂ :=
  Matrix.of fun r x => M (y + pad.1, r) (x.1 + pad.1, x.2) * PauliBinary.sign (pad.2 ⬝ᵥ x.1)

/-- A single fixed Pauli branch, read at the decoded outcome. Its coefficient still
outputs the original prover report register. -/
def retainedDecodedPauliBranch {m : ℕ} {A B : Type*} (R : Masks m → Matrix B A ℂ)
    (y : Word m) (q : Masks m) : Matrix B (Word m × A) ℂ :=
  Matrix.of fun r x =>
    if x.1 = y + q.1 then PauliBinary.sign (q.2 ⬝ᵥ x.1) * R q r x.2 else 0

private theorem retainedPaddedBranch_character {m : ℕ} {A B : Type*}
    (R : Masks m → Matrix B A ℂ) (y : Word m) (p : Masks m) :
    retainedPaddedBranch (measuredPauliExpansion R) y p =
      PauliBinary.sign (p.2 ⬝ᵥ y) • ∑ q : Masks m,
        padCharacter q p • retainedDecodedPauliBranch R y q := by
  classical
  ext r x
  simp only [retainedPaddedBranch, measuredPauliExpansion, retainedDecodedPauliBranch, padCharacter,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have he : x.1 + p.1 = y + p.1 + q.1 ↔ x.1 = y + q.1 := by
    rw [add_right_comm y, add_right_cancel_iff]
  by_cases h : x.1 = y + q.1
  · rw [if_pos h, if_pos (he.mpr h)]
    have hPhase : q.2 ⬝ᵥ (x.1 + p.1) + p.2 ⬝ᵥ x.1 =
        p.2 ⬝ᵥ y + (q.2 ⬝ᵥ p.1 + q.1 ⬝ᵥ p.2) + q.2 ⬝ᵥ x.1 := by
      rw [dotProduct_add, h, dotProduct_add p.2, dotProduct_comm q.1 p.2]
      abel
    simp only [PauliBinary.sign_add] at hPhase ⊢
    calc
      _ = PauliBinary.sign (q.2 ⬝ᵥ (x.1 + p.1) + p.2 ⬝ᵥ x.1) * R q r x.2 := by
        rw [PauliBinary.sign_add]; ring
      _ = _ := by rw [hPhase]; simp only [PauliBinary.sign_add]; ring
  · simp [h, he]

private theorem conjugate_sum_char {m : ℕ} {A B C : Type*} [Fintype A]
    (F : Masks m → Matrix B A ℂ) (G : Masks m → Matrix C A ℂ) (τ : Matrix A A ℂ) (pad : Masks m) :
    (∑ q, padCharacter q pad • F q) * τ * (∑ q, padCharacter q pad • G q)ᴴ =
      ∑ q, ∑ r, (padCharacter q pad * star (padCharacter r pad)) • (F q * τ * (G r)ᴴ) := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

set_option maxHeartbeats 800000 in
/-- Fixed decoded-outcome partial twirl for a paired term. Both sets of retained output
indices stay intact, even when the two attacks have different output spaces. -/
theorem retainedReport_partial_twirl_cross {m : ℕ} {A B C : Type*} [Fintype A]
    (R : Masks m → Matrix B A ℂ) (S : Masks m → Matrix C A ℂ)
    (τ : Matrix (Word m × A) (Word m × A) ℂ) (y : Word m) :
    (Fintype.card (Masks m) : ℂ)⁻¹ •
      (∑ p : Masks m, retainedPaddedBranch (measuredPauliExpansion R) y p * τ *
        (retainedPaddedBranch (measuredPauliExpansion S) y p)ᴴ) =
      ∑ q : Masks m, retainedDecodedPauliBranch R y q * τ * (retainedDecodedPauliBranch S y q)ᴴ := by
  classical
  let F := retainedDecodedPauliBranch R y
  let G := retainedDecodedPauliBranch S y
  let d : ℂ := Fintype.card (Masks m)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hPhase (p : Masks m) :
      let left : Matrix B (Word m × A) ℂ := ∑ q, padCharacter q p • F q
      let right : Matrix C (Word m × A) ℂ := ∑ q, padCharacter q p • G q
      (PauliBinary.sign (p.2 ⬝ᵥ y) • left) * τ * (PauliBinary.sign (p.2 ⬝ᵥ y) • right)ᴴ = left * τ * rightᴴ := by
    dsimp only
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_sign, sign_mul_self, one_smul]
  simp_rw [retainedPaddedBranch_character]
  change d⁻¹ • (∑ p, (PauliBinary.sign (p.2 ⬝ᵥ y) • (∑ q, padCharacter q p • F q)) * τ *
    (PauliBinary.sign (p.2 ⬝ᵥ y) • (∑ q, padCharacter q p • G q))ᴴ) = _
  simp_rw [hPhase, conjugate_sum_char]
  calc
    _ = d⁻¹ • ∑ q : Masks m, ∑ r : Masks m, ∑ p : Masks m,
        (padCharacter q p * star (padCharacter r p)) • (F q * τ * (G r)ᴴ) := by
      apply congrArg (fun W : Matrix B C ℂ => d⁻¹ • W)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [← Finset.sum_smul, padCharacter_orthogonal]
      simp only [ite_smul, zero_smul, Fintype.sum_ite_eq, ← Finset.smul_sum, smul_smul,
        show (Fintype.card (Masks m) : ℂ) = d from rfl, inv_mul_cancel₀ hd, one_smul, F, G]

/-- Fixed decoded-outcome partial twirl on a single attack. -/
theorem retainedReport_partial_twirl {m : ℕ} {A B : Type*} [Fintype A]
    (R : Masks m → Matrix B A ℂ) (τ : Matrix (Word m × A) (Word m × A) ℂ) (y : Word m) :
    (Fintype.card (Masks m) : ℂ)⁻¹ •
      (∑ p : Masks m, retainedPaddedBranch (measuredPauliExpansion R) y p * τ *
        (retainedPaddedBranch (measuredPauliExpansion R) y p)ᴴ) =
      ∑ q : Masks m, retainedDecodedPauliBranch R y q * τ * (retainedDecodedPauliBranch R y q)ᴴ :=
  retainedReport_partial_twirl_cross R R τ y

private theorem unscaledWalsh_inversion {m : ℕ} (f : Word m → ℂ) (x : Word m) :
    (∑ z : Word m, PauliBinary.sign (z ⬝ᵥ x) * ((Fintype.card (Word m) : ℂ)⁻¹ *
        ∑ y : Word m, PauliBinary.sign (z ⬝ᵥ y) * f y)) = f x := by
  classical
  let d : ℂ := Fintype.card (Word m)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = ∑ z : Word m, ∑ y : Word m, d⁻¹ * (PauliBinary.sign ((x + y) ⬝ᵥ z) * f y) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [dotProduct_comm (x + y) z, dotProduct_add, PauliBinary.sign_add]
      ring
    _ = d⁻¹ * ∑ y : Word m, (∑ z : Word m, PauliBinary.sign ((x + y) ⬝ᵥ z)) * f y := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      simp only [sum_character_all_words, add_eq_zero_iff, ite_mul, zero_mul, Fintype.sum_ite_eq]
      change d⁻¹ * (d * f x) = f x
      rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- The actual coefficient of an arbitrary rectangular measured-register map. -/
noncomputable def measuredPauliCoeff {m : ℕ} {A B : Type*}
    (M : Matrix (Word m × B) (Word m × A) ℂ) (q : Masks m) : Matrix B A ℂ :=
  Matrix.of fun r s => (Fintype.card (Word m) : ℂ)⁻¹ *
    ∑ x : Word m, PauliBinary.sign (q.2 ⬝ᵥ x) * M (x + q.1, r) (x, s)

theorem measuredPauliExpansion_coeff {m : ℕ} {A B : Type*}
    (M : Matrix (Word m × B) (Word m × A) ℂ) :
    measuredPauliExpansion (measuredPauliCoeff M) = M := by
  classical
  ext ⟨y,r⟩ ⟨x,s⟩
  simp only [measuredPauliExpansion, Matrix.of_apply, Fintype.sum_prod_type, measuredPauliCoeff]
  rw [Finset.sum_eq_single (x + y)]
  · have hYX : y + (x + y) = x := by
      calc
        _ = x + (y + y) := by abel
        _ = _ := by rw [word_add_self, add_zero]
    simp only [hYX]
    exact (unscaledWalsh_inversion (fun t => M (t + (x + y), r) (t, s)) x).trans (by
      rw [← add_assoc, word_add_self, zero_add])
  · intro u _ hu
    have he : x ≠ y + u := by
      intro h
      apply hu
      rw [h, add_right_comm, word_add_self, zero_add]
    simp [he]
  · simp

/-- The retained-report identity holds for any joint measured-register attack, without a
separability assumption on either the map or the premeasurement operator. -/
theorem retainedReport_partial_twirl_actual {m : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (Word m × B) (Word m × A) ℂ) (τ : Matrix (Word m × A) (Word m × A) ℂ)
    (y : Word m) :
    (Fintype.card (Masks m) : ℂ)⁻¹ •
      (∑ p : Masks m, retainedPaddedBranch M y p * τ * (retainedPaddedBranch M y p)ᴴ) =
      ∑ q : Masks m, retainedDecodedPauliBranch (measuredPauliCoeff M) y q * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff M) y q)ᴴ := by
  have h := retainedReport_partial_twirl (measuredPauliCoeff M) τ y
  rwa [measuredPauliExpansion_coeff] at h

/-- Coherent histories can carry different measured-register maps on the two sides.
The same measured pad removes the off-diagonal Pauli terms. -/
theorem retainedReport_partial_twirl_cross_actual {m : ℕ} {A B C : Type*} [Fintype A]
    (M : Matrix (Word m × B) (Word m × A) ℂ) (N : Matrix (Word m × C) (Word m × A) ℂ)
    (τ : Matrix (Word m × A) (Word m × A) ℂ) (y : Word m) :
    (Fintype.card (Masks m) : ℂ)⁻¹ •
      (∑ p : Masks m, retainedPaddedBranch M y p * τ * (retainedPaddedBranch N y p)ᴴ) =
      ∑ q : Masks m, retainedDecodedPauliBranch (measuredPauliCoeff M) y q * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff N) y q)ᴴ := by
  have h := retainedReport_partial_twirl_cross (measuredPauliCoeff M) (measuredPauliCoeff N) τ y
  rwa [measuredPauliExpansion_coeff, measuredPauliExpansion_coeff] at h

open scoped Kronecker ComplexConjugate in
/-- The measured-register identity of Section 13 with arbitrary decoded-outcome
feedback. Both cross-term sides have the same public report and decoded outcome. -/
theorem retainedReport_cross_feedback {m : ℕ} {A B C : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (Word m × B) (Word m × A) ℂ) (N : Matrix (Word m × C) (Word m × A) ℂ)
    (τ : Matrix (Word m × A) (Word m × A) ℂ) (F : Word m → Matrix A A ℂ) (phase : Word m → ℂ)
    (hPhase : ∀ y, ‖phase y‖ = 1) (accepted : Finset (Word m)) :
    let lifted (y : Word m) := (1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ F y
    (Fintype.card (Masks m) : ℂ)⁻¹ • (∑ p : Masks m, ∑ y ∈ accepted,
      (retainedPaddedBranch M y p * (phase y • lifted y)) * τ *
        (retainedPaddedBranch N y p * (phase y • lifted y))ᴴ) =
      ∑ q : Masks m, ∑ y ∈ accepted,
        (retainedDecodedPauliBranch (measuredPauliCoeff M) y q * lifted y) * τ *
          (retainedDecodedPauliBranch (measuredPauliCoeff N) y q * lifted y)ᴴ := by
  let lifted (y : Word m) := (1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ F y
  let ρ (y : Word m) := lifted y * τ * (lifted y)ᴴ
  have hUnit (y : Word m) : star (phase y) * phase y = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hPhase, one_pow, Complex.ofReal_one]
  have hLeft (p : Masks m) (y : Word m) :
      (retainedPaddedBranch M y p * (phase y • lifted y)) * τ *
          (retainedPaddedBranch N y p * (phase y • lifted y))ᴴ =
        retainedPaddedBranch M y p * ρ y * (retainedPaddedBranch N y p)ᴴ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul, smul_smul,
      hUnit, one_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ρ]
  have hRight (q : Masks m) (y : Word m) :
      (retainedDecodedPauliBranch (measuredPauliCoeff M) y q * lifted y) * τ *
          (retainedDecodedPauliBranch (measuredPauliCoeff N) y q * lifted y)ᴴ =
        retainedDecodedPauliBranch (measuredPauliCoeff M) y q * ρ y *
          (retainedDecodedPauliBranch (measuredPauliCoeff N) y q)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ρ]
  change (Fintype.card (Masks m) : ℂ)⁻¹ • (∑ p : Masks m, ∑ y ∈ accepted,
    (retainedPaddedBranch M y p * (phase y • lifted y)) * τ *
      (retainedPaddedBranch N y p * (phase y • lifted y))ᴴ) =
    ∑ q : Masks m, ∑ y ∈ accepted,
      (retainedDecodedPauliBranch (measuredPauliCoeff M) y q * lifted y) * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff N) y q * lifted y)ᴴ
  simp only [hLeft, hRight]
  rw [Finset.sum_comm, Finset.smul_sum]
  simp_rw [retainedReport_partial_twirl_cross_actual]
  exact Finset.sum_comm

/-- The verifier may select any subset of decoded outcomes before forgetting the temporary
outcome; the original retained report labels remain in both output matrices. -/
theorem retainedReport_postselected_twirl {m : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (Word m × B) (Word m × A) ℂ) (τ : Matrix (Word m × A) (Word m × A) ℂ)
    (accept : Finset (Word m)) :
    (Fintype.card (Masks m) : ℂ)⁻¹ •
      (∑ p : Masks m, ∑ y ∈ accept, retainedPaddedBranch M y p * τ * (retainedPaddedBranch M y p)ᴴ) =
      ∑ q : Masks m, ∑ y ∈ accept, retainedDecodedPauliBranch (measuredPauliCoeff M) y q * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff M) y q)ᴴ := by
  rw [Finset.sum_comm, Finset.smul_sum]
  simp_rw [retainedReport_partial_twirl_actual]
  exact Finset.sum_comm

/-- Decoded report set of the concrete zero-state trap distillation circuit, in the
publicly rotated measurement coordinates. -/
noncomputable def trapZeroDistillAccepted (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) :
    Finset (Word (3 * (3 * 7 ^ v))) :=
  open Classical in
  Finset.univ.filter fun y =>
    trapZeroAcceptZ v (trapUnpermute π (trapBlock y 0)) ∧
    trapZeroAcceptX v (trapUnpermute π (trapBlock y 1)) ∧
    trapZeroAcceptZ v (trapUnpermute π (trapBlock y 2))

/-- The twirl preserves the accepted branch of the concrete zero-state trap decoder
whilst keeping the prover's public record. -/
theorem retainedReport_trapZero_twirl (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v)))
    {A B : Type*} [Fintype A]
    (M : Matrix (Word (3 * (3 * 7 ^ v)) × B) (Word (3 * (3 * 7 ^ v)) × A) ℂ)
    (τ : Matrix (Word (3 * (3 * 7 ^ v)) × A) (Word (3 * (3 * 7 ^ v)) × A) ℂ) :
    let accept := trapZeroDistillAccepted v π
    let m := 3 * (3 * 7 ^ v)
    (Fintype.card (Masks m) : ℂ)⁻¹ •
      (∑ p : Masks m, ∑ y ∈ accept, retainedPaddedBranch M y p * τ * (retainedPaddedBranch M y p)ᴴ) =
      ∑ q : Masks m, ∑ y ∈ accept, retainedDecodedPauliBranch (measuredPauliCoeff M) y q * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff M) y q)ᴴ :=
  retainedReport_postselected_twirl M τ (trapZeroDistillAccepted v π)

section ReferenceMass

open scoped Kronecker

private def measuredPauli {m : ℕ} (q : Masks m) : Matrix (Word m) (Word m) ℂ :=
  Matrix.of fun y x => if x = y + q.1 then PauliBinary.sign (q.2 ⬝ᵥ x) else 0

private theorem measuredPauliExpansion_kronecker {m : ℕ} {A B : Type*}
    (R : Masks m → Matrix B A ℂ) :
    measuredPauliExpansion R = ∑ q : Masks m, measuredPauli q ⊗ₖ R q := by
  ext y x
  simp only [measuredPauliExpansion, measuredPauli, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, ite_mul, zero_mul]

private theorem shift_eq_iff {m : ℕ} (x y a : Word m) : x = y + a ↔ y = x + a := by
  constructor <;> intro h <;> rw [h, add_assoc, word_add_self, add_zero]

private theorem measuredPauli_trace_inner {m : ℕ} (q r : Masks m) :
    ((measuredPauli q)ᴴ * measuredPauli r).trace =
      if q = r then (Fintype.card (Word m) : ℂ) else 0 := by
  classical
  have hRow (x : Word m) :
      (∑ y : Word m, star (measuredPauli q y x) * measuredPauli r y x) =
        if q.1 = r.1 then PauliBinary.sign ((q.2 + r.2) ⬝ᵥ x) else 0 := by
    rw [Finset.sum_eq_single (x + q.1)]
    · have hDiag : x = x + q.1 + q.1 := by rw [add_assoc, word_add_self, add_zero]
      simp only [measuredPauli, Matrix.of_apply, if_pos hDiag]
      by_cases h : q.1 = r.1
      · have hDiag' : x = x + q.1 + r.1 := by simpa only [← h] using hDiag
        rw [if_pos h, if_pos hDiag', star_sign, add_dotProduct, PauliBinary.sign_add]
      · have hNe : x ≠ x + q.1 + r.1 := by
          intro he
          apply h
          have hz : x + 0 = x + (q.1 + r.1) := by simpa only [add_zero, add_assoc] using he
          exact (add_eq_zero_iff _ _).mp (add_left_cancel hz).symm
        rw [if_neg hNe, if_neg h, mul_zero]
    · intro y _ hy
      have h : ¬x = y + q.1 := fun h => hy ((shift_eq_iff ..).mp h)
      simp [measuredPauli, h]
    · simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hRow]
  by_cases h : q.1 = r.1
  · simp only [if_pos h, sum_character_all_words, add_eq_zero_iff]
    have he : q = r ↔ q.2 = r.2 := ⟨congrArg Prod.snd, Prod.ext h⟩
    simp only [he]
  · have hNe : q ≠ r := fun he => h (congrArg Prod.fst he)
    simp [h, hNe]

/-- The sum of residual Pauli weights is the original weight with the consumed register
maximally mixed. Retained output records may be arbitrary and are all included in the trace. -/
theorem retainedReport_reference_trace {m : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix (Word m × B) (Word m × A) ℂ) (Ω : Matrix A A ℂ) :
    (∑ q : Masks m, (measuredPauliCoeff M q * Ω * (measuredPauliCoeff M q)ᴴ).trace) =
      (M * ((((Fintype.card (Word m) : ℂ)⁻¹) • (1 : Matrix (Word m) (Word m) ℂ)) ⊗ₖ Ω) * Mᴴ).trace := by
  classical
  let d : ℂ := Fintype.card (Word m)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let R := measuredPauliCoeff M
  have hM : M = ∑ q, measuredPauli q ⊗ₖ R q :=
    (measuredPauliExpansion_coeff M).symm.trans (measuredPauliExpansion_kronecker R)
  have hCross (q r : Masks m) :
      ((measuredPauli q ⊗ₖ R q) * ((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ Ω) *
        (measuredPauli r ⊗ₖ R r)ᴴ).trace =
        if q = r then d * (R q * Ω * (R q)ᴴ).trace else 0 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.trace_kronecker, Matrix.trace_mul_comm, measuredPauli_trace_inner]
    by_cases h : q = r
    · subst r
      simp [d]
    · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
  change (∑ q : Masks m, (R q * Ω * (R q)ᴴ).trace) = _
  symm
  rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hTrace :
      (M * ((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ Ω) * Mᴴ).trace =
        ∑ r : Masks m, ∑ q : Masks m, if q = r then d * (R q * Ω * (R q)ᴴ).trace else 0 := by
    rw [hM]
    simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, hCross]
  rw [hTrace]
  simp only [Fintype.sum_ite_eq', ← Finset.mul_sum, ← mul_assoc]
  change d⁻¹ * d * ∑ q, (R q * Ω * (R q)ᴴ).trace = _
  rw [inv_mul_cancel₀ hd, one_mul]

end ReferenceMass

end QSampVerif.Distillation
