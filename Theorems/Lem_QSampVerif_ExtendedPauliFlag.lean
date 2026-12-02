import Theorems.Lem_QSampVerif_ExtendedPauliExtraction

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms
open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

/-- The central generator becomes a Hermitian involution on the sector where
its square acts as minus identity. Its eigenvalue records the conjugation flag. -/
noncomputable def centralFlag (ρ : ExtendedPauli n →* Matrix D D ℂ) : Matrix D D ℂ :=
  (-Complex.I) • ρ (central n 1)

private theorem centralOne_square (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) :
    ρ (central n 1) * ρ (central n 1) = -1 := by
  rw [← map_mul, central_mul]
  exact hCentral

private theorem centralOne_adjoint (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    (ρ (central n 1))ᴴ = -ρ (central n 1) := by
  have hInv : (central n 1)⁻¹ = central n 3 := by
    apply inv_eq_of_mul_eq_one_right
    rw [central_mul]
    rfl
  rw [hAdjoint, hInv, show central n 3 = central n 2 * central n 1 from (central_mul (n := n) 2 1).symm,
    map_mul, hCentral, Matrix.neg_mul, Matrix.one_mul]

theorem centralFlag_adjoint (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    (centralFlag ρ)ᴴ = centralFlag ρ := by
  rw [centralFlag, Matrix.conjTranspose_smul, centralOne_adjoint ρ hAdjoint hCentral,
    show star (-Complex.I) = Complex.I by simp, smul_neg, ← neg_smul]

theorem centralFlag_square (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) : centralFlag ρ * centralFlag ρ = 1 := by
  rw [centralFlag, Matrix.smul_mul, Matrix.mul_smul, smul_smul, centralOne_square ρ hCentral,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul, neg_neg]

theorem centralFlag_commutes (ρ : ExtendedPauli n →* Matrix D D ℂ) (g : ExtendedPauli n) :
    centralFlag ρ * ρ g = ρ g * centralFlag ρ := by
  rw [centralFlag, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, ← map_mul, central_commutes]

private def flagSign (flag : Bool) : ℂ := if flag then -1 else 1

/-- The flag is an exact orthogonal split into the two possible phases of the
central character. Either projection is allowed to have zero range. -/
noncomputable def centralFlagSpace (ρ : ExtendedPauli n →* Matrix D D ℂ) (flag : Bool) :
    Matrix D D ℂ := (1 / 2 : ℂ) • (1 + flagSign flag • centralFlag ρ)

theorem centralFlagSpace_adjoint (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (b : Bool) :
    (centralFlagSpace ρ b)ᴴ = centralFlagSpace ρ b := by
  cases b <;>
    simp [centralFlagSpace, flagSign, Matrix.conjTranspose_smul,
      centralFlag_adjoint ρ hAdjoint hCentral]

theorem centralFlagSpace_sum (ρ : ExtendedPauli n →* Matrix D D ℂ) :
    centralFlagSpace ρ false + centralFlagSpace ρ true = 1 := by
  simp only [centralFlagSpace, flagSign, if_true, if_false, Bool.false_eq_true, one_smul, neg_one_smul]
  module

theorem centralFlagSpace_mul (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) (a b : Bool) :
    centralFlagSpace ρ a * centralFlagSpace ρ b = if a = b then centralFlagSpace ρ a else 0 := by
  cases a <;> cases b <;>
    simp only [centralFlagSpace, flagSign, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false,
      one_smul, neg_one_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      centralFlag_square ρ hCentral] <;> module

theorem centralFlagSpace_commutes (ρ : ExtendedPauli n →* Matrix D D ℂ) (b : Bool) (g : ExtendedPauli n) :
    centralFlagSpace ρ b * ρ g = ρ g * centralFlagSpace ρ b := by
  unfold centralFlagSpace
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_one, centralFlag_commutes ρ g]

private theorem centralFlag_fixed (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) (b : Bool) :
    centralFlag ρ * centralFlagSpace ρ b = flagSign b • centralFlagSpace ρ b := by
  cases b <;>
    simp only [centralFlagSpace, flagSign, if_true, if_false, Bool.false_eq_true, one_smul, neg_one_smul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg,
      centralFlag_square ρ hCentral] <;> module

theorem centralOne_on_flag (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) (b : Bool) :
    ρ (central n 1) * centralFlagSpace ρ b = (Complex.I * flagSign b) • centralFlagSpace ρ b := by
  have h := congrArg (Complex.I • ·) (centralFlag_fixed ρ hCentral b)
  simpa only [centralFlag, Matrix.smul_mul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using h

/-- Record the central character alongside the canonical computational-basis
label, keeping the unmeasured multiplicity space. -/
noncomputable def flaggedExtract (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    Matrix (Bool × (Word n × D)) D ℂ :=
  Matrix.of fun q j => ((toExactPauli ρ hAdjoint hCentral).extract * centralFlagSpace ρ q.1) q.2 j

theorem flaggedExtract_isometry (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    (flaggedExtract ρ hAdjoint hCentral)ᴴ * flaggedExtract ρ hAdjoint hCentral = 1 := by
  let E := (toExactPauli ρ hAdjoint hCentral).extract
  have h : (flaggedExtract ρ hAdjoint hCentral)ᴴ * flaggedExtract ρ hAdjoint hCentral =
      ∑ b : Bool, (E * centralFlagSpace ρ b)ᴴ * (E * centralFlagSpace ρ b) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedExtract, Matrix.of_apply,
      Matrix.sum_apply, Fintype.sum_prod_type, E]
  rw [h]
  have hOne : Eᴴ * E = 1 := extract_XZ_isometry ρ hAdjoint hCentral
  have hEach (b : Bool) : (E * centralFlagSpace ρ b)ᴴ * (E * centralFlagSpace ρ b) =
      centralFlagSpace ρ b := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, centralFlagSpace_adjoint ρ hAdjoint hCentral]
    rw [← Matrix.mul_assoc Eᴴ E, hOne, Matrix.one_mul, centralFlagSpace_mul ρ hCentral, if_pos rfl]
  simp only [hEach, Fintype.sum_bool, add_comm (centralFlagSpace ρ true), centralFlagSpace_sum]

/-- The central generator acts as the phase `i` or `-i` indicated by the
extracted flag, on every initial state. -/
theorem flaggedExtract_central (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)
    (ψ : D → ℂ) (q : Bool × (Word n × D)) :
    (flaggedExtract ρ hAdjoint hCentral).mulVec ((ρ (central n 1)).mulVec ψ) q =
      (Complex.I * flagSign q.1) * (flaggedExtract ρ hAdjoint hCentral).mulVec ψ q := by
  let E := (toExactPauli ρ hAdjoint hCentral).extract
  let P := centralFlagSpace ρ q.1
  change (E * P).mulVec ((ρ (central n 1)).mulVec ψ) q.2 =
    (Complex.I * flagSign q.1) * (E * P).mulVec ψ q.2
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, centralFlagSpace_commutes,
    centralOne_on_flag ρ hCentral, Matrix.mul_smul, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]

theorem flaggedExtract_X (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)
    (x : Word n) (ψ : D → ℂ) (b : Bool) (y : Word n) (i : D) :
    (flaggedExtract ρ hAdjoint hCentral).mulVec ((ρ (xWord (bitsOfZMod x))).mulVec ψ) (b, y, i) =
      (flaggedExtract ρ hAdjoint hCentral).mulVec ψ (b, y + x, i) := by
  let r := toExactPauli ρ hAdjoint hCentral
  let P := centralFlagSpace ρ b
  have hBlock (v : D → ℂ) (w : Word n) :
      (flaggedExtract ρ hAdjoint hCentral).mulVec v (b, w, i) =
        r.extract.mulVec (P.mulVec v) (w, i) := by
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [hBlock, hBlock]
  have hComm : P.mulVec ((r.X x).mulVec ψ) = (r.X x).mulVec (P.mulVec ψ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun A => A.mulVec ψ) (centralFlagSpace_commutes ρ b (xWord (bitsOfZMod x)))
  change r.extract.mulVec (P.mulVec ((r.X x).mulVec ψ)) (y, i) =
    r.extract.mulVec (P.mulVec ψ) (y + x, i)
  rw [hComm, r.extract_X]

theorem flaggedExtract_Z (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)
    (z : Word n) (ψ : D → ℂ) (b : Bool) (y : Word n) (i : D) :
    (flaggedExtract ρ hAdjoint hCentral).mulVec ((ρ (zWord (bitsOfZMod z))).mulVec ψ) (b, y, i) =
      PauliBinary.sign (z ⬝ᵥ y) * (flaggedExtract ρ hAdjoint hCentral).mulVec ψ (b, y, i) := by
  let r := toExactPauli ρ hAdjoint hCentral
  let P := centralFlagSpace ρ b
  have hBlock (v : D → ℂ) :
      (flaggedExtract ρ hAdjoint hCentral).mulVec v (b, y, i) =
        r.extract.mulVec (P.mulVec v) (y, i) := by
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [hBlock, hBlock]
  have hComm : P.mulVec ((r.Z z).mulVec ψ) = (r.Z z).mulVec (P.mulVec ψ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun A => A.mulVec ψ) (centralFlagSpace_commutes ρ b (zWord (bitsOfZMod z)))
  change r.extract.mulVec (P.mulVec ((r.Z z).mulVec ψ)) (y, i) =
    PauliBinary.sign (z ⬝ᵥ y) * r.extract.mulVec (P.mulVec ψ) (y, i)
  rw [hComm, r.extract_Z]

end QSampVerif.ExtendedPauli
