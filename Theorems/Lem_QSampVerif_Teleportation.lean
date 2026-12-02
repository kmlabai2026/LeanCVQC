import Theorems.Lem_QSampVerif_PadDowngrade
import Solutions.Sol_QSampVerif_lemma_4_3

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

private theorem controlledZ_sq :
    controlled pauliZ * controlled pauliZ = (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [controlled, pauliZ, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The encrypted CZ pulls the two updated pads to the left of the plaintext CZ. -/
theorem encryptedCZ_pad_order (x y : ZMod 2) (t u : ZMod 8) :
    let k := updateCZ x t y u
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      controlled pauliZ * (padXT x t ⊗ₖ padXT y u) =
        phase • ((padXT k.1 k.2.1 ⊗ₖ padXT k.2.2.1 k.2.2.2) * controlled pauliZ) := by
  obtain ⟨phase, hNorm, h⟩ := VerifiedMilestones.lemma_4_3 x y t u
  refine ⟨phase, hNorm, ?_⟩
  have he := congrArg (fun M => controlled pauliZ * M * controlled pauliZ) h
  simp only [Matrix.mul_assoc, controlledZ_sq, Matrix.mul_one, Matrix.mul_smul] at he
  simpa only [← Matrix.mul_assoc (controlled pauliZ) (controlled pauliZ), controlledZ_sq,
    Matrix.one_mul, Matrix.smul_mul] using he

private abbrev TwoPadKeys := ZMod 2 × ZMod 8 × ZMod 2 × ZMod 8

private def updatedCZKeys (k : TwoPadKeys) : TwoPadKeys := updateCZ k.1 k.2.1 k.2.2.1 k.2.2.2

private theorem updatedCZKeys_involutive : Function.Involutive updatedCZKeys := by
  rintro ⟨x, t, y, u⟩
  have zeroDouble (a : ZMod 2) : 4 * (a.val : ZMod 8) + 4 * (a.val : ZMod 8) = 0 := by
    rw [← add_mul, show (4 + 4 : ZMod 8) = 0 by decide, zero_mul]
  simp only [updatedCZKeys, updateCZ, add_assoc, zeroDouble, add_zero]

/-- The CZ key update exchanges uniform keys with uniform keys. -/
def updateCZEquiv : TwoPadKeys ≃ TwoPadKeys where
  toFun := updatedCZKeys
  invFun := updatedCZKeys
  left_inv := updatedCZKeys_involutive
  right_inv := updatedCZKeys_involutive

private def signOnExponent (x : ZMod 2) (a : ZMod 8) : ZMod 8 := if x = 0 then a else -a

private theorem signOnExponent_self (x : ZMod 2) (a : ZMod 8) :
    signOnExponent x (signOnExponent x a) = a := by
  by_cases hx : x = 0 <;> simp [signOnExponent, hx]

/-- The public masked `T` exponent in the ciphertext teleportation protocol of Section 4. -/
def teleportInstruction (c : ZMod 8) (x : ZMod 2) (t : ZMod 8) (r : ZMod 2) : ZMod 8 :=
  signOnExponent x (c - t + 4 * (r.val : ZMod 8))

private def recoverInstructionKey (c : ZMod 8) (x : ZMod 2) (r : ZMod 2) (δ : ZMod 8) : ZMod 8 :=
  c + 4 * (r.val : ZMod 8) - signOnExponent x δ

private theorem recover_teleportInstruction (c : ZMod 8) (x : ZMod 2) (t : ZMod 8) (r : ZMod 2) :
    recoverInstructionKey c x r (teleportInstruction c x t r) = t := by
  unfold recoverInstructionKey teleportInstruction
  rw [signOnExponent_self]
  ring

private theorem teleportInstruction_recover (c : ZMod 8) (x r : ZMod 2) (δ : ZMod 8) :
    teleportInstruction c x (recoverInstructionKey c x r δ) r = δ := by
  unfold recoverInstructionKey teleportInstruction
  rw [show c - (c + 4 * (r.val : ZMod 8) - signOnExponent x δ) + 4 * (r.val : ZMod 8) =
    signOnExponent x δ by ring, signOnExponent_self]

/-- With the target exponent fixed, the raw uniform pad keys and verifier mask are in
bijection with the new coordinates. In particular, the public instruction is independent
of the surviving pad and mask bits. -/
def teleportKeyEquiv (c : ZMod 8) :
    TwoPadKeys × ZMod 2 ≃ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 8 × ZMod 8 :=
  (Equiv.prodCongr updateCZEquiv (Equiv.refl _)).trans
    { toFun := fun p =>
        (p.2, p.1.1, p.1.2.2.1, p.1.2.2.2, teleportInstruction c p.1.1 p.1.2.1 p.2)
      invFun := fun p =>
        ((p.2.1, recoverInstructionKey c p.2.1 p.1 p.2.2.2.2, p.2.2.1, p.2.2.2.1), p.1)
      left_inv := by
        rintro ⟨⟨x, t, y, u⟩, r⟩
        simp only [recover_teleportInstruction]
      right_inv := by
        rintro ⟨r, x, y, u, δ⟩
        simp only [teleportInstruction_recover] }

/-- The key update that consumes the decoded outcome also preserves uniform keys. -/
def teleportOutputKeyEquiv (β : ZMod 2) : (ZMod 2 × ZMod 8) ≃ (ZMod 2 × ZMod 8) where
  toFun := fun p => (p.1 + β, signOnExponent β p.2)
  invFun := fun p => (p.1 - β, signOnExponent β p.2)
  left_inv := by rintro ⟨x, t⟩; simp [signOnExponent_self]
  right_inv := by rintro ⟨x, t⟩; simp [signOnExponent_self]

private theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert

private theorem hadamard_mul_Z : hadamard * pauliZ = pauliX * hadamard := by
  ext i j
  cases i <;> cases j <;> simp [hadamard, pauliX, pauliZ, Matrix.mul_apply]

private theorem hadamard_mul_X : hadamard * pauliX = pauliZ * hadamard := by
  ext i j
  cases i <;> cases j <;> simp [hadamard, pauliX, pauliZ, Matrix.mul_apply]

private theorem pauliZ_mul_X : pauliZ * pauliX = (-1 : ℂ) • (pauliX * pauliZ) := by
  ext i j
  cases i <;> cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply]

private theorem hadamard_shift (c : ZMod 8) (r : ZMod 2) :
    hadamard * gateT ^ (4 * (r.val : ZMod 8) + c).val =
      pauliX ^ r.val * (hadamard * gateT ^ c.val) := by
  rcases bit_cases r with rfl | rfl
  · simp
  · simp only [ZMod.val_one, Nat.cast_one, mul_one, pow_one]
    rw [gateT_pow_add, show (4 : ZMod 8).val = 4 from rfl, gateT_pow_four_eq_pauliZ,
      ← Matrix.mul_assoc, hadamard_mul_Z, Matrix.mul_assoc]

private theorem pauliZ_mul_X_pow (r : ZMod 2) : pauliZ * pauliX ^ r.val =
    ((-1 : ℂ) ^ r.val) • (pauliX ^ r.val * pauliZ) := by
  rcases bit_cases r with rfl | rfl
  · simp
  · simpa only [ZMod.val_one, pow_one] using pauliZ_mul_X

/-- The masked phase command leaves the measured wire with a Pauli pad. This is the
single-qubit operator identity in the uniformity-preserving teleportation lemma. -/
theorem teleportInstruction_pad (c t : ZMod 8) (x r : ZMod 2) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (hadamard * gateT ^ (teleportInstruction c x t r).val) * padXT x t =
        ω • (pauliX ^ r.val * pauliZ ^ x.val * (hadamard * gateT ^ c.val)) := by
  rcases bit_cases x with rfl | rfl
  · let δ := teleportInstruction c 0 t r
    have hδ : δ + t = 4 * (r.val : ZMod 8) + c := by
      simp only [δ, teleportInstruction, signOnExponent, if_true]
      ring
    refine ⟨1, norm_one, ?_⟩
    simp only [padXT, ZMod.val_zero, pow_zero, Matrix.one_mul, Matrix.mul_one, one_smul]
    change hadamard * gateT ^ δ.val * gateT ^ t.val = _
    rw [Matrix.mul_assoc, ← gateT_pow_add, hδ, hadamard_shift]
  · let δ := teleportInstruction c 1 t r
    have hδ : t - δ = 4 * (r.val : ZMod 8) + c := by
      simp only [δ, teleportInstruction, signOnExponent, one_ne_zero, if_false]
      ring
    obtain ⟨ω, hω, hMove⟩ := gateT_mul_pauliX δ t
    refine ⟨ω * (-1 : ℂ) ^ r.val, by simp [norm_pow, hω], ?_⟩
    simp only [padXT, ZMod.val_one, pow_one]
    change hadamard * gateT ^ δ.val * (pauliX * gateT ^ t.val) = _
    rw [Matrix.mul_assoc hadamard, ← Matrix.mul_assoc (gateT ^ δ.val), hMove, Matrix.mul_smul,
      ← Matrix.mul_assoc hadamard, hadamard_mul_X, Matrix.mul_assoc, hδ, hadamard_shift,
      ← Matrix.mul_assoc pauliZ, pauliZ_mul_X_pow, Matrix.smul_mul, smul_smul]

/-- The raw teleportation identity (Section 4). The branch `b` has amplitude `1/√2`
relative to the byproduct-corrected single-qubit evolution. -/
theorem teleport_before_measurement (c : ZMod 8) (ψ : Bool → ℂ) :
    (((hadamard * gateT ^ c.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ) *ᵥ
      (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2) =
    fun p : Bool × Bool => ((Real.sqrt 2 : ℂ)⁻¹) *
      ((pauliX ^ p.1.toNat * (hadamard * gateT ^ c.val)) *ᵥ ψ) p.2 := by
  funext ⟨b, q⟩
  cases b <;> cases q <;>
    simp [hadamard, gateT, Matrix.diagonal_pow, pauliZ, pauliX, controlled, equatorialState,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type] <;> ring

end QSampVerif
