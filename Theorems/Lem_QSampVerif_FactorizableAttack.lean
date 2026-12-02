import Theorems.Lem_QSampVerif_PhysicalCrossTerms
import Definitions.Def_QSampVerif_refMass

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate

/-- A single Kraus operator is trace nonincreasing on positive inputs exactly when its
input-side square is bounded by the identity. We use the matrix inequality as the predicate. -/
def IsKrausContraction {A B : Type*} [Fintype B] [DecidableEq A]
    (K : Matrix B A ℂ) : Prop := Kᴴ * K ≤ 1

theorem IsKrausContraction.mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] (K : Matrix C B ℂ) (L : Matrix B A ℂ)
    (hK : IsKrausContraction K) (hL : IsKrausContraction L) : IsKrausContraction (K * L) := by
  unfold IsKrausContraction at *
  apply Matrix.le_iff.mpr
  have hDiff : (1 : Matrix A A ℂ) - (K * L)ᴴ * (K * L) =
      (1 - Lᴴ * L) + Lᴴ * (1 - Kᴴ * K) * L := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  rw [hDiff]
  exact (Matrix.le_iff.mp hL).add ((Matrix.le_iff.mp hK).conjTranspose_mul_mul_same L)

/-- Padding an additional auxiliary register by the identity preserves contraction. -/
theorem IsKrausContraction.kronecker_one {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq R] (K : Matrix B A ℂ) (hK : IsKrausContraction K) :
    IsKrausContraction (K ⊗ₖ (1 : Matrix R R ℂ)) := by
  unfold IsKrausContraction at *
  apply Matrix.le_iff.mpr
  have hDiff : (1 : Matrix (A × R) (A × R) ℂ) -
      (K ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (K ⊗ₖ (1 : Matrix R R ℂ)) =
        ((1 : Matrix A A ℂ) - Kᴴ * K) ⊗ₖ (1 : Matrix R R ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.one_kronecker_one]
    ext ⟨a, r⟩ ⟨b, s⟩
    simp only [Matrix.sub_apply, Matrix.kronecker_apply, sub_mul]
  rw [hDiff]
  exact (Matrix.le_iff.mp hK).kronecker Matrix.PosSemidef.one

theorem IsKrausContraction.trace_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (K : Matrix B A ℂ) (hK : IsKrausContraction K)
    (ρ : Matrix A A ℂ) (hρ : ρ.PosSemidef) : ((K * ρ * Kᴴ).trace).re ≤ ρ.trace.re := by
  have h := physicalCrossTerm_self_nonneg (1 - Kᴴ * K) ρ (Matrix.le_iff.mp hK) hρ
    (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re] at h
  rw [Matrix.trace_mul_cycle]
  exact sub_nonneg.mp h

/-- Plaintext operators are applied independently within the designated bad support.
The same support can be used across refinements while their local maps vary. -/
def copywisePlaintextOperator {I B : Type*} [Fintype I] [DecidableEq B] [DecidableEq I]
    (S : Finset I) (localOps : I → Matrix B B ℂ) : Matrix (I → B) (I → B) ℂ :=
  Matrix.of fun x y => ∏ i, (if i ∈ S then localOps i else 1) (x i) (y i)

/-- The branch operator of the factorizable attack before the classical key register is
recorded. The order is local plaintext operation, then the pad, then the common outer attack. -/
def factorizableAttackBranch {B R : Type*} [Fintype B] [Fintype R] [DecidableEq R]
    (outer : Matrix (B × R) (B × R) ℂ) (pad plaintext : Matrix B B ℂ) :
    Matrix (B × R) (B × R) ℂ :=
  outer * ((pad * plaintext) ⊗ₖ (1 : Matrix R R ℂ))

theorem factorizableAttackBranch_contraction {B R : Type*} [Fintype B] [Fintype R]
    [DecidableEq B] [DecidableEq R] (outer : Matrix (B × R) (B × R) ℂ) (pad plaintext : Matrix B B ℂ)
    (hOuter : IsKrausContraction outer) (hPad : padᴴ * pad = 1) (hPlain : IsKrausContraction plaintext) :
    IsKrausContraction (factorizableAttackBranch outer pad plaintext) := by
  have hP : IsKrausContraction pad := hPad.le
  have hpadded : IsKrausContraction ((pad * plaintext) ⊗ₖ (1 : Matrix R R ℂ)) :=
    IsKrausContraction.kronecker_one (pad * plaintext)
      (IsKrausContraction.mul pad plaintext hP hPlain)
  exact IsKrausContraction.mul outer _ hOuter hpadded

/-- Reference mass is nonnegative on positive inputs, with zero mass detecting precisely
the operators that vanish on the range of the reference factor. -/
theorem refMass_factor_zero_iff {A B : Type*} [Fintype A] [Fintype B]
    (F : Matrix A A ℂ) (K : Matrix B A ℂ) :
    refMass (Fᴴ * F) K = 0 ↔ K * Fᴴ = 0 := by
  let L := K * Fᴴ
  have h : refMass (Fᴴ * F) K = (L * Lᴴ).trace.re := by
    simp only [refMass, L, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hReal : (L * Lᴴ).trace.im = 0 := by
    have hHerm : (L * Lᴴ)ᴴ = L * Lᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hIm := congrArg Complex.im ((Matrix.trace_conjTranspose _).symm.trans (congrArg Matrix.trace hHerm))
    change -(L * Lᴴ).trace.im = (L * Lᴴ).trace.im at hIm
    linarith
  rw [h]
  have hZero : (L * Lᴴ).trace.re = 0 ↔ (L * Lᴴ).trace = 0 := by
    constructor
    · intro hRe
      exact Complex.ext (by simpa using hRe) (by simpa using hReal)
    · intro hTrace
      simp [hTrace]
  exact hZero.trans Matrix.trace_mul_conjTranspose_self_eq_zero_iff

/-- A zero-mass operator makes the cross term vanish on every input supported by the
reference factor. In Section 13 the factor has the fixed auxiliary ket as its range. -/
theorem refMass_zero_cross_left {A B : Type*} [Fintype A] [Fintype B]
    (F X : Matrix A A ℂ) (K L : Matrix B A ℂ) (hK : refMass (Fᴴ * F) K = 0) :
    K * (Fᴴ * X * F) * Lᴴ = 0 := by
  have hz := (refMass_factor_zero_iff F K).mp hK
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]

theorem refMass_zero_cross_right {A B : Type*} [Fintype A] [Fintype B]
    (F X : Matrix A A ℂ) (K L : Matrix B A ℂ) (hL : refMass (Fᴴ * F) L = 0) :
    K * (Fᴴ * X * F) * Lᴴ = 0 := by
  have hz : F * Lᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose ((refMass_factor_zero_iff F L).mp hL)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using h
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]

end QSampVerif
