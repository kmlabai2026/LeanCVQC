import Definitions.Def_QSampVerif_updateCZ

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- The public correction in the cut-and-choose protocol of Section 6. -/
def downgradeCommand (x : ZMod 2) (t : ZMod 8) : ZMod 4 :=
  if x = 0 then -(t.val : ZMod 4) else (t.val : ZMod 4)

/-- The retained Pauli `Z` key after applying the public correction. -/
def downgradePhase (x : ZMod 2) (t : ZMod 8) : ZMod 2 :=
  let τ := (downgradeCommand x t).val
  let exponent : ℤ := (t.val : ℤ) + (if x = 0 then (τ : ℤ) else -(τ : ℤ))
  ((exponent / 4 : ℤ) : ZMod 2)

private def recoverPadExponent (x z : ZMod 2) (τ : ZMod 4) : ZMod 8 :=
  (if x = 0 then -(τ.val : ZMod 8) else (τ.val : ZMod 8)) + 4 * (z.val : ZMod 8)

/-- For uniform keys, the Pauli keys and the public command are independent uniform coordinates.
The equivalence encodes the change of variables and its specified inverse. -/
def downgradeKeyEquiv : (ZMod 2 × ZMod 8) ≃ (ZMod 2 × ZMod 2 × ZMod 4) where
  toFun p := (p.1, downgradePhase p.1 p.2, downgradeCommand p.1 p.2)
  invFun p := (p.1, recoverPadExponent p.1 p.2.1 p.2.2)
  left_inv := by decide
  right_inv := by decide

private lemma exponent_zero (t : ZMod 8) :
    ((downgradeCommand 0 t).val + t.val) % 8 = 4 * (downgradePhase 0 t).val := by decide +revert

private lemma exponent_one (t : ZMod 8) :
    t.val = ((downgradeCommand 1 t).val + 4 * (downgradePhase 1 t).val) % 8 := by decide +revert

noncomputable def eighthRoot : ℂ := Complex.exp (Complex.I * Real.pi / 4)

theorem eighthRoot_sq : eighthRoot ^ 2 = Complex.I := by
  rw [eighthRoot, ← Complex.exp_nat_mul]
  change Complex.exp ((2 : ℂ) * (Complex.I * Real.pi / 4)) = Complex.I
  rw [show (2 : ℂ) * (Complex.I * Real.pi / 4) = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

lemma eighthRoot_four : eighthRoot ^ 4 = -1 := by
  rw [eighthRoot, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  ring

private lemma eighthRoot_eight : eighthRoot ^ 8 = 1 := by
  rw [show 8 = 4 * 2 by decide, pow_mul, eighthRoot_four]
  norm_num

lemma eighthRoot_norm : ‖eighthRoot‖ = 1 := by
  simp [eighthRoot, Complex.norm_exp, Complex.mul_re]

theorem eighthRoot_pow_add (a b : ZMod 8) : eighthRoot ^ (a + b).val = eighthRoot ^ a.val * eighthRoot ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod (a.val + b.val) eighthRoot_eight, pow_add]

theorem gateT_pow_four_eq_pauliZ : gateT ^ 4 = pauliZ := by
  have h := eighthRoot_four
  dsimp [eighthRoot] at h
  ext i j
  cases i <;> cases j <;> simp [gateT, pauliZ, Matrix.diagonal_pow, h]

private theorem gateT_pow_eight_eq_one : gateT ^ 8 = 1 := by
  have h := eighthRoot_eight
  dsimp [eighthRoot] at h
  ext i j
  cases i <;> cases j <;> simp [gateT, Matrix.diagonal_pow, h]

/-- The `T` gate respects addition of its exponents modulo eight. -/
theorem gateT_pow_add (a b : ZMod 8) : gateT ^ (a + b).val = gateT ^ a.val * gateT ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod (a.val + b.val) gateT_pow_eight_eq_one, pow_add]

/-- Moving `X` through the phase power negates its exponent with the displayed scalar. -/
theorem gateT_mul_pauliX_phase (a b : ZMod 8) :
    gateT ^ a.val * pauliX * gateT ^ b.val =
      eighthRoot ^ a.val • (pauliX * gateT ^ (b - a).val) := by
  have hPhase : eighthRoot ^ b.val = eighthRoot ^ a.val * eighthRoot ^ (b - a).val := by
    rw [← pow_add, pow_eq_pow_mod (a.val + (b - a).val) eighthRoot_eight,
      ← ZMod.val_add, show a + (b - a) = b by ring]
  dsimp [eighthRoot] at hPhase ⊢
  ext i j
  cases i <;> cases j <;>
    simp [gateT, pauliX, Matrix.diagonal_pow, Matrix.mul_apply, hPhase]

/-- The same commutation identity with its scalar retained only up to unit norm. -/
theorem gateT_mul_pauliX (a b : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ gateT ^ a.val * pauliX * gateT ^ b.val =
      ω • (pauliX * gateT ^ (b - a).val) :=
  ⟨eighthRoot ^ a.val, by simp [norm_pow, eighthRoot_norm], gateT_mul_pauliX_phase a b⟩

/-- Given the equatorial preparation label and a fresh `X` key, compute the initial `T` key
used by the verifier in Protocol 14.1. -/
def equatorPadExponent (x : ZMod 2) (u : ZMod 8) : ZMod 8 := if x = 0 then u else -u

/-- The uniform equatorial label and fresh `X` key give a uniform pair of pad keys. -/
def equatorPadKeyEquiv : (ZMod 2 × ZMod 8) ≃ (ZMod 2 × ZMod 8) where
  toFun p := (p.1, equatorPadExponent p.1 p.2)
  invFun p := (p.1, equatorPadExponent p.1 p.2)
  left_inv := by
    rintro ⟨x, u⟩
    by_cases h : x = 0 <;> simp [equatorPadExponent, h]
  right_inv := by
    rintro ⟨x, u⟩
    by_cases h : x = 0 <;> simp [equatorPadExponent, h]

/-- The two computational-basis amplitudes of the equatorial state with label `u`. -/
noncomputable def equatorialState (u : ZMod 8) : Bool → ℂ :=
  fun b => ((Real.sqrt 2 : ℂ)⁻¹) * if b then eighthRoot ^ u.val else 1

private lemma zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The prepared equatorial state is a padded `|+⟩` with the verifier's chosen keys. -/
theorem padXT_apply_equator (x : ZMod 2) (u : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      padXT x (equatorPadExponent x u) *ᵥ equatorialState 0 = ω • equatorialState u := by
  rcases zero_or_one x with rfl | rfl
  · refine ⟨1, norm_one, ?_⟩
    funext b
    cases b <;>
      simp [padXT, equatorPadExponent, gateT, eighthRoot, equatorialState, Matrix.diagonal_pow,
        Matrix.mulVec, dotProduct, mul_comm]
  · have hProd : eighthRoot ^ (-u).val * eighthRoot ^ u.val = 1 := by
      rw [← pow_add, pow_eq_pow_mod ((-u).val + u.val) eighthRoot_eight, ← ZMod.val_add, neg_add_cancel]
      rfl
    refine ⟨eighthRoot ^ (-u).val, by simp [norm_pow, eighthRoot_norm], ?_⟩
    dsimp [eighthRoot] at hProd ⊢
    funext b
    cases b <;>
      simp [padXT, equatorPadExponent, gateT, eighthRoot, equatorialState, pauliX, ZMod.val_one,
        Matrix.diagonal_pow, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [← mul_assoc, mul_comm _ ((Real.sqrt 2 : ℂ)⁻¹), mul_assoc, hProd, mul_one]

/-- A computational-basis preparation uses the label as the `X` key. Any `T` key
represents the same prepared basis state. -/
theorem padXT_apply_basis_zero (x : ZMod 2) (t : ZMod 8) :
    padXT x t *ᵥ (Pi.single false (1 : ℂ)) = Pi.single (decide (x = 1)) (1 : ℂ) := by
  rcases zero_or_one x with rfl | rfl <;> funext b <;> cases b <;>
    simp [padXT, gateT, pauliX, ZMod.val_one, Matrix.diagonal_pow, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The Section 6 correction sends `X^x T^t` to the retained Pauli pad, up to a scalar of
unit norm. -/
theorem padDowngrade (x : ZMod 2) (t : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      gateT ^ (downgradeCommand x t).val * padXT x t =
        ω • (pauliX ^ x.val * pauliZ ^ (downgradePhase x t).val) := by
  rcases zero_or_one x with rfl | rfl
  · let τ := (downgradeCommand 0 t).val
    let z := (downgradePhase 0 t).val
    have hPhase : eighthRoot ^ τ * eighthRoot ^ t.val = (-1 : ℂ) ^ z := by
      rw [← pow_add, pow_eq_pow_mod (τ + t.val) eighthRoot_eight]
      rw [exponent_zero, pow_mul, eighthRoot_four]
    refine ⟨1, norm_one, ?_⟩
    change gateT ^ τ * padXT 0 t = (1 : ℂ) • (pauliX ^ (0 : ZMod 2).val * pauliZ ^ z)
    dsimp [eighthRoot] at hPhase
    ext i j
    cases i <;> cases j <;>
      simp [padXT, gateT, pauliZ, Matrix.diagonal_pow, Matrix.mul_apply, hPhase]
  · let τ := (downgradeCommand 1 t).val
    let z := (downgradePhase 1 t).val
    have hPhase : eighthRoot ^ t.val = eighthRoot ^ τ * (-1 : ℂ) ^ z := by
      have h : t.val = (τ + 4 * z) % 8 := exponent_one t
      rw [h, ← pow_eq_pow_mod (τ + 4 * z) eighthRoot_eight, pow_add, pow_mul, eighthRoot_four]
    refine ⟨eighthRoot ^ τ, by simp [norm_pow, eighthRoot_norm], ?_⟩
    change gateT ^ τ * padXT 1 t = eighthRoot ^ τ • (pauliX ^ (1 : ZMod 2).val * pauliZ ^ z)
    dsimp [eighthRoot] at hPhase ⊢
    ext i j
    cases i <;> cases j <;>
      simp [padXT, gateT, pauliX, pauliZ, ZMod.val_one, Matrix.diagonal_pow, Matrix.mul_apply,
        hPhase]

end QSampVerif
