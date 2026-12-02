import Theorems.Lem_QSampVerif_DistillationOuterResidual
import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker

private abbrev Word (m : ℕ) := Fin m → ZMod 2

/-- The reference for all live ciphertext coordinates, tensored with the
unchanged auxiliary reference. -/
noncomputable def liveReference (L : Type*) [Fintype L] [DecidableEq L] {S : Type*}
    (Ω : Matrix S S ℂ) : Matrix (L × S) (L × S) ℂ :=
  (((Fintype.card L : ℂ)⁻¹) • (1 : Matrix L L ℂ)) ⊗ₖ Ω

/-- Any honest unitary on the live ciphertext leaves the reference unchanged. -/
theorem liveReference_unitary {L S : Type*} [Fintype L] [Fintype S] [DecidableEq L] [DecidableEq S]
    (U : Matrix L L ℂ) (hU : U * Uᴴ = 1) (Ω : Matrix S S ℂ) :
    (U ⊗ₖ (1 : Matrix S S ℂ)) * liveReference L Ω * (U ⊗ₖ (1 : Matrix S S ℂ))ᴴ =
      liveReference L Ω := by
  unfold liveReference
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

/-- Separate the consumed physical coordinates while leaving the auxiliary
basis untouched. -/
def liveBasisSplit {m : ℕ} {L₀ L S : Type*} (split : L₀ ≃ Word m × L) :
    Word m × (L × S) ≃ L₀ × S :=
  (Equiv.prodAssoc (Word m) L S).symm.trans (split.symm.prodCongr (Equiv.refl S))

/-- The live reference splits into an independent consumed register and the
reference on the smaller surviving ciphertext and auxiliary system. -/
theorem liveReference_split {m : ℕ} {L₀ L S : Type*}
    [Fintype L₀] [Fintype L] [DecidableEq L₀] [DecidableEq L]
    (split : L₀ ≃ Word m × L) (Ω : Matrix S S ℂ) :
    (liveReference L₀ Ω).submatrix (liveBasisSplit split) (liveBasisSplit split) =
      extendMeasuredReference m (liveReference L Ω) := by
  ext ⟨x,a,r⟩ ⟨y,b,s⟩
  have hCard : (Fintype.card L₀ : ℂ) = (Fintype.card (Word m) : ℂ) * Fintype.card L := by
    rw [Fintype.card_congr split, Fintype.card_prod, Nat.cast_mul]
  have hIndex : split.symm (x, a) = split.symm (y, b) ↔ x = y ∧ a = b := by
    simp only [split.symm.injective.eq_iff, Prod.mk.injEq]
  change ((liveReference L₀ Ω) (split.symm (x,a),r) (split.symm (y,b),s)) = _
  simp only [liveReference, extendMeasuredReference, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, hCard, mul_inv_rev, hIndex]
  by_cases hxy : x = y <;> by_cases hab : a = b <;> simp [hxy, hab]
  ring

private theorem basisPermutation_adjoint {L N : Type*} [DecidableEq L] [DecidableEq N] (e : N ≃ L) :
    (e.toPEquiv.toMatrix : Matrix N L ℂ)ᴴ = e.symm.toPEquiv.toMatrix := by
  rw [Matrix.conjTranspose, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm]
  ext i j
  simp only [Matrix.map_apply, Matrix.transpose_apply, PEquiv.toMatrix_apply, apply_ite, star_one, star_zero]
  split <;> simp_all

private theorem basisPermutation_isometry {L N : Type*} [Fintype N] [DecidableEq L] [DecidableEq N] (e : N ≃ L) :
    (e.toPEquiv.toMatrix : Matrix N L ℂ)ᴴ * (e.toPEquiv.toMatrix : Matrix N L ℂ) =
      (1 : Matrix L L ℂ) := by
  rw [basisPermutation_adjoint, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans,
    Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

private theorem basisPermutation_conjugate {L N : Type*} [Fintype L] [DecidableEq L] [DecidableEq N]
    (e : N ≃ L) (A : Matrix L L ℂ) :
    (e.toPEquiv.toMatrix : Matrix N L ℂ) * A * (e.toPEquiv.toMatrix : Matrix N L ℂ)ᴴ =
      A.submatrix e e := by
  rw [basisPermutation_adjoint, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Equiv.symm_symm, Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id]

/-- The exact honest transport needed by an adaptive outer reference step. It
runs the public live-ciphertext unitary and reindexes the chosen consumed wires. -/
def liveTransport {m : ℕ} {L₀ L S : Type*} [Fintype L₀] [Fintype S] [DecidableEq L₀] [DecidableEq S]
    (split : L₀ ≃ Word m × L) (U : Matrix L₀ L₀ ℂ) :
    Matrix (Word m × (L × S)) (L₀ × S) ℂ :=
  (liveBasisSplit split).toPEquiv.toMatrix * (U ⊗ₖ (1 : Matrix S S ℂ))

theorem liveTransport_isometry {m : ℕ} {L₀ L S : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (split : L₀ ≃ Word m × L) (U : Matrix L₀ L₀ ℂ) (hU : Uᴴ * U = 1) :
    (liveTransport (S := S) split U)ᴴ * liveTransport (S := S) split U = 1 := by
  let P : Matrix (Word m × (L × S)) (L₀ × S) ℂ := (liveBasisSplit split).toPEquiv.toMatrix
  let G := U ⊗ₖ (1 : Matrix S S ℂ)
  change (P * G)ᴴ * (P * G) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc _ Pᴴ _, ← Matrix.mul_assoc Pᴴ P G]
  rw [show Pᴴ * P = 1 from basisPermutation_isometry (liveBasisSplit split), Matrix.one_mul]
  dsimp only [G]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hU, Matrix.one_mul, Matrix.one_kronecker_one]

/-- The physical live-wire transport supplies the product-reference compatibility
witness for every round. -/
theorem liveTransport_reference {m : ℕ} {L₀ L S : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (split : L₀ ≃ Word m × L) (U : Matrix L₀ L₀ ℂ) (hU : U * Uᴴ = 1) (Ω : Matrix S S ℂ) :
    liveTransport (S := S) split U * liveReference L₀ Ω * (liveTransport (S := S) split U)ᴴ =
      extendMeasuredReference m (liveReference L Ω) := by
  let e : Word m × (L × S) ≃ L₀ × S := liveBasisSplit split
  let P : Matrix (Word m × (L × S)) (L₀ × S) ℂ := e.toPEquiv.toMatrix
  let G := U ⊗ₖ (1 : Matrix S S ℂ)
  change P * G * liveReference L₀ Ω * (P * G)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = P * (G * liveReference L₀ Ω * Gᴴ) * Pᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show G * liveReference L₀ Ω * Gᴴ = liveReference L₀ Ω from liveReference_unitary U hU Ω]
      exact (basisPermutation_conjugate e (liveReference L₀ Ω)).trans (liveReference_split split Ω)

end QSampVerif.Distillation
