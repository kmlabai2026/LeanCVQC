import Definitions.Def_QSampVerif_refMass
import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

private def stackRows {I A B : Type*} (K : I → Matrix B A ℂ) : Matrix (I × B) A ℂ :=
  Matrix.of fun p a => K p.1 p.2 a

private theorem stackRows_adjoint_mul {I A B : Type*} [Fintype I] [Fintype B]
    (K : I → Matrix B A ℂ) : (stackRows K)ᴴ * stackRows K = ∑ i, (K i)ᴴ * K i := by
  ext a b
  simp only [stackRows, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.sum_apply, Fintype.sum_prod_type]

private theorem refMass_stackRows {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (ρ : Matrix A A ℂ) (K : I → Matrix B A ℂ) :
    refMass ρ (stackRows K) = ∑ i, refMass ρ (K i) := by
  simp only [refMass, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    stackRows, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.re_sum]

private theorem refMass_real_smul_operator {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix A A ℂ) (K : Matrix B A ℂ) (r : ℝ) :
    refMass ρ (r • K) = r ^ 2 * refMass ρ K := by
  simp only [refMass, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  ring

/-- The two group registers of the Gowers–Hatami isometry, before its Fourier
change of basis. This is Definition 3.17 of Holler and Natarajan. -/
noncomputable def groupDilation {G A : Type*} [Group G] [Fintype G]
    (f : G → Matrix A A ℂ) : Matrix ((G × G) × A) A ℂ :=
  stackRows fun p : G × G => (Fintype.card G : ℝ)⁻¹ • f (p.2 * p.1⁻¹)

theorem groupDilation_mulVec_entry {G A : Type*} [Group G] [Fintype G] [Fintype A]
    (f : G → Matrix A A ℂ) (ψ : A → ℂ) (g h : G) (a : A) :
    (groupDilation f *ᵥ ψ) ((g, h), a) =
      (Fintype.card G : ℝ)⁻¹ • (f (h * g⁻¹) *ᵥ ψ) a := by
  change (((Fintype.card G : ℝ)⁻¹ • f (h * g⁻¹)) *ᵥ ψ) a = _
  rw [Matrix.smul_mulVec, Pi.smul_apply]

theorem groupDilation_isometry {G A : Type*} [Group G] [Fintype G] [Fintype A] [DecidableEq A]
    (f : G → Matrix A A ℂ) (hf : ∀ g, (f g)ᴴ * f g = 1) : (groupDilation f)ᴴ * groupDilation f = 1 := by
  have hCard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [groupDilation, stackRows_adjoint_mul, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hf, Finset.sum_const, Finset.card_univ, Fintype.card_prod]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hScale : (↑(Fintype.card G * Fintype.card G) : ℝ) *
      ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) = 1 := by
    push_cast
    field_simp
  rw [hScale, one_smul]

private def groupDilationPerm {G A : Type*} [Group G] (g : G) : Equiv.Perm ((G × G) × A) :=
  ((Equiv.mulLeft g).prodCongr (Equiv.refl G)).prodCongr (Equiv.refl A)

/-- Left translation on the Fourier register, with both other registers untouched. -/
def groupDilationAction {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (g : G) : Matrix ((G × G) × A) ((G × G) × A) ℂ :=
  (groupDilationPerm g⁻¹).permMatrix ℂ

theorem groupDilationAction_entry {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (g : G) (p q : (G × G) × A) :
    groupDilationAction g p q = if ((g⁻¹ * p.1.1, p.1.2), p.2) = q then 1 else 0 := by
  rcases p with ⟨⟨x, y⟩, z⟩
  simp [groupDilationAction, PEquiv.toMatrix_apply, groupDilationPerm]

theorem groupDilationAction_one {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A] :
    (groupDilationAction (1 : G) : Matrix ((G × G) × A) ((G × G) × A) ℂ) = 1 := by
  have he : (groupDilationPerm (1 : G) : Equiv.Perm ((G × G) × A)) = 1 := by
    apply Equiv.ext
    rintro ⟨⟨t, u⟩, a⟩
    change ((1 * t, u), a) = ((t, u), a)
    rw [one_mul]
  simp only [groupDilationAction, inv_one, he, Matrix.permMatrix_one]

theorem groupDilationAction_mul {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    [Fintype G] [Fintype A] (g h : G) :
    (groupDilationAction (g * h) : Matrix ((G × G) × A) ((G × G) × A) ℂ) =
      groupDilationAction g * groupDilationAction h := by
  have he : groupDilationPerm (g * h)⁻¹ =
      (groupDilationPerm h⁻¹ : Equiv.Perm ((G × G) × A)) * groupDilationPerm g⁻¹ := by
    apply Equiv.ext
    rintro ⟨⟨t, u⟩, a⟩
    simp [groupDilationPerm, Equiv.Perm.mul_apply, _root_.mul_inv_rev, mul_assoc]
  simp only [groupDilationAction, he, Matrix.permMatrix_mul]

theorem groupDilationAction_adjoint {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (g : G) :
    ((groupDilationAction g : Matrix ((G × G) × A) ((G × G) × A) ℂ))ᴴ =
      groupDilationAction g⁻¹ := by
  have hi : (groupDilationPerm g⁻¹ : Equiv.Perm ((G × G) × A))⁻¹ = groupDilationPerm g := by
    apply Equiv.ext
    rintro ⟨⟨t, u⟩, a⟩
    change (((g⁻¹)⁻¹ * t, u), a) = ((g * t, u), a)
    rw [inv_inv]
  rw [groupDilationAction, Matrix.conjTranspose_permMatrix, hi, groupDilationAction, inv_inv]

/-- If all candidate group words use the same signed phase convention, the
regular-representation dilation lies exactly in the corresponding sector. -/
theorem groupDilation_central_sign {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (f : G → Matrix A A ℂ) (c : G)
    (hSign : ∀ g, f (g * c) = -f g) :
    groupDilationAction c * groupDilation f = -groupDilation f := by
  have hPerm : groupDilationAction c * groupDilation f =
      (groupDilation f).submatrix (groupDilationPerm c⁻¹) id :=
    PEquiv.toMatrix_toPEquiv_mul (groupDilationPerm c⁻¹) (groupDilation f)
  rw [hPerm]
  ext ⟨⟨t, u⟩, k⟩ j
  change ((Fintype.card G : ℝ)⁻¹ • f (u * (c⁻¹ * t)⁻¹)) k j =
    -(((Fintype.card G : ℝ)⁻¹ • f (u * t⁻¹)) k j)
  have hArg : u * (c⁻¹ * t)⁻¹ = (u * t⁻¹) * c := by simp [_root_.mul_inv_rev, mul_assoc]
  rw [hArg, hSign, smul_neg, Matrix.neg_apply]

/-- The minus sector of a central involution on the regular-representation
register, with both spectator registers retained. -/
noncomputable def groupDilationMinusSector {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (c : G) : Matrix ((G × G) × A) ((G × G) × A) ℂ :=
  (1 / 2 : ℂ) • (1 - groupDilationAction c)

theorem groupDilationMinusSector_adjoint {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (c : G) (hc : c * c = 1) :
    ((groupDilationMinusSector c : Matrix ((G × G) × A) ((G × G) × A) ℂ))ᴴ =
      groupDilationMinusSector c := by
  have hi : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  simp [groupDilationMinusSector, Matrix.conjTranspose_smul, groupDilationAction_adjoint, hi]

theorem groupDilationMinusSector_square {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (c : G) (hc : c * c = 1) :
    (groupDilationMinusSector c : Matrix ((G × G) × A) ((G × G) × A) ℂ) *
      groupDilationMinusSector c = groupDilationMinusSector c := by
  let L : Matrix ((G × G) × A) ((G × G) × A) ℂ := groupDilationAction c
  have hL : L * L = 1 := by
    dsimp only [L]
    rw [← groupDilationAction_mul, hc, groupDilationAction_one]
  change ((1 / 2 : ℂ) • (1 - L)) * ((1 / 2 : ℂ) • (1 - L)) = (1 / 2 : ℂ) • (1 - L)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hL]
  module

theorem groupDilationMinusSector_commutes {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (c g : G) (hc : c * g = g * c) :
    (groupDilationMinusSector c : Matrix ((G × G) × A) ((G × G) × A) ℂ) *
      groupDilationAction g = groupDilationAction g * groupDilationMinusSector c := by
  simp only [groupDilationMinusSector, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, ← groupDilationAction_mul, hc]

theorem groupDilationMinusSector_fixes {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (f : G → Matrix A A ℂ) (c : G)
    (hSign : ∀ g, f (g * c) = -f g) :
    groupDilationMinusSector c * groupDilation f = groupDilation f := by
  let B := (G × G) × A
  let R : Matrix B B ℂ := groupDilationAction c
  let V := groupDilation f
  ext p q
  have hRow : (∑ i, R p i * V i q) = -V p q :=
    congrFun (congrFun (groupDilation_central_sign f c hSign) p) q
  have hId : (∑ i, (1 : Matrix B B ℂ) p i * V i q) = V p q := by
    simp [Matrix.one_apply]
  change (∑ i, (1 / 2 : ℂ) * ((1 : Matrix B B ℂ) p i - R p i) * V i q) = V p q
  simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hRow, hId]
  ring

/-- The squared intertwining error of the explicit dilation equals the uniform
average multiplication defect on the input density, without a square-root loss.
This is the regular-representation form of Holler–Natarajan Theorem 3.1. -/
theorem groupDilation_intertwining_mass {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (f : G → Matrix A A ℂ) (g : G) (ρ : Matrix A A ℂ) :
    refMass ρ (groupDilation f * f g - groupDilationAction g * groupDilation f) =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, refMass ρ (f h * f g - f (h * g)) := by
  let c : ℝ := (Fintype.card G : ℝ)⁻¹
  have hCard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAction : groupDilation f * f g - groupDilationAction g * groupDilation f =
      stackRows fun p : G × G => c • (f (p.2 * p.1⁻¹) * f g - f ((p.2 * p.1⁻¹) * g)) := by
    have hPerm : groupDilationAction g * groupDilation f =
        (groupDilation f).submatrix (groupDilationPerm g⁻¹) id :=
      PEquiv.toMatrix_toPEquiv_mul (groupDilationPerm g⁻¹) (groupDilation f)
    rw [hPerm]
    ext ⟨⟨t, u⟩, k⟩ j
    have hArg : u * (g⁻¹ * t)⁻¹ = (u * t⁻¹) * g := by
      simp [_root_.mul_inv_rev, mul_assoc]
    have hPermAt : (groupDilationPerm g⁻¹ : Equiv.Perm ((G × G) × A)) ((t, u), k) =
        ((g⁻¹ * t, u), k) := rfl
    simp only [groupDilation, Matrix.submatrix_apply, hPermAt, id_eq, stackRows, Matrix.sub_apply,
      Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_sub, Complex.real_smul, Finset.mul_sum,
      hArg]
    congr 1
    apply Finset.sum_congr rfl
    intro _ _
    ring
  rw [hAction, refMass_stackRows, Fintype.sum_prod_type]
  simp only [refMass_real_smul_operator, ← Finset.mul_sum]
  have hReindex (t : G) : (∑ u : G, refMass ρ (f (u * t⁻¹) * f g - f ((u * t⁻¹) * g))) =
      ∑ h, refMass ρ (f h * f g - f (h * g)) :=
    Fintype.sum_equiv (Equiv.mulRight t⁻¹) _ _ (fun _ => rfl)
  simp only [hReindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
  rw [← mul_assoc]
  have hs : ((Fintype.card G : ℝ)⁻¹) ^ 2 * (Fintype.card G : ℝ) = (Fintype.card G : ℝ)⁻¹ := by
    field_simp
  rw [hs]

/-- The intertwining identity persists after the unitary change of basis used in
the noncommutative Fourier transform. The hypothesis is precisely unitarity of
the full transformation, including its identity action on the untouched registers. -/
theorem groupDilation_fourier_intertwining {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (f : G → Matrix A A ℂ) (g : G) (ρ : Matrix A A ℂ)
    (Q : Matrix ((G × G) × A) ((G × G) × A) ℂ) (hQ : Qᴴ * Q = 1) :
    let V := Q * groupDilation f
    let R := Q * groupDilationAction g * Qᴴ
    refMass ρ (V * f g - R * V) = (Fintype.card G : ℝ)⁻¹ * ∑ h, refMass ρ (f h * f g - f (h * g)) := by
  let V := Q * groupDilation f
  let L : Matrix ((G × G) × A) ((G × G) × A) ℂ := groupDilationAction g
  let R := Q * L * Qᴴ
  let D := groupDilation f * f g - L * groupDilation f
  have hFrame : R * V = Q * (L * groupDilation f) := by
    calc
      _ = Q * (L * ((Qᴴ * Q) * groupDilation f)) := by simp only [R, V, Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.one_mul]
  have hKey : V * f g - R * V = Q * D := by
    simp only [hFrame, D, V, Matrix.mul_sub, Matrix.mul_assoc]
  have hTrace : refMass ρ (Q * D) = refMass ρ D := by
    have hMatrix : (Q * D) * ρ * (Q * D)ᴴ = Q * (D * ρ * Dᴴ) * Qᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [refMass, refMass, hMatrix, Matrix.trace_mul_comm (Q * (D * ρ * Dᴴ)),
      ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  change refMass ρ (V * f g - R * V) = _
  rw [hKey, hTrace]
  exact groupDilation_intertwining_mass f g ρ

end QSampVerif
