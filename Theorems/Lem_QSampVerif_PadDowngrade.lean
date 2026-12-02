import Definitions.Def_QSampVerif_updateCZ

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms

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

private noncomputable def eighthRoot : ℂ := Complex.exp (Complex.I * Real.pi / 4)

private lemma eighthRoot_four : eighthRoot ^ 4 = -1 := by
  rw [eighthRoot, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  ring

private lemma eighthRoot_eight : eighthRoot ^ 8 = 1 := by
  rw [show 8 = 4 * 2 by decide, pow_mul, eighthRoot_four]
  norm_num

private lemma eighthRoot_norm : ‖eighthRoot‖ = 1 := by
  simp [eighthRoot, Complex.norm_exp, Complex.mul_re]

/-- The Section 6 correction sends `X^x T^t` to the retained Pauli pad, up to a scalar of
unit norm. -/
theorem padDowngrade (x : ZMod 2) (t : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      gateT ^ (downgradeCommand x t).val * padXT x t =
        ω • (pauliX ^ x.val * pauliZ ^ (downgradePhase x t).val) := by
  have hx : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with rfl | rfl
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
