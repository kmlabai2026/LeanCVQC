import Theorems.Lem_QSampVerif_EncryptedBellMeasurement
import Theorems.Lem_QSampVerif_TrapCodePauliFrame
import Theorems.Lem_QSampVerif_DistillationCircuit

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- Encoded output-endpoint amplitudes of the ideal H-decorated EPR state, with arbitrary
reference on the incoming data. The other two registers are encoded by the Bell operation. -/
noncomputable def hadamardMagicInput {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (ψ : Bool → Ref → ℂ) (ij : Bool × Bool) (u : Report v × Ref) : ℂ :=
  encrypt π k (encodeWithTraps v
    (fun o r => (↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o ij.2 * ψ ij.1 r)) u.1 u.2

theorem hadamardMagicInput_eq_pair {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (ψ : Bool → Ref → ℂ) (ij : Bool × Bool) (u : Report v × Ref) :
    hadamardMagicInput v π k ψ ij u = encrypt π k (encodeWithTraps v
      (fun o r => Distillation.hadamardPair ij.2 o * ψ ij.1 r)) u.1 u.2 := by
  unfold hadamardMagicInput
  have h (i o : Bool) :
      (↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o i = Distillation.hadamardPair i o := by
    have hhalf : ((↑(Real.sqrt 2) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    cases i <;> cases o <;>
      simp [hadamard, Distillation.hadamardPair, ← pow_two, hhalf]
  simp only [h]

private theorem encrypt_encoded_scale {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (c : ℂ) (ψ : Bool → Ref → ℂ) (a : Report v) (r : Ref) :
    encrypt π k (encodeWithTraps v (fun b t => c * ψ b t)) a r =
      c * encrypt π k (encodeWithTraps v ψ) a r := by
  unfold encrypt encodeWithTraps
  by_cases ht : zeroTraps (rawZIndex π k a)
  · simp only [if_pos ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp [ht]

/-- Honest Hadamard consumption gives the framed encoding of H applied to the input.
For each of the four decoded Bell records, erasing the physical record yields one quarter
of the same ideal Hadamard output encrypted under that report's updated pad. -/
theorem reportDensity_encryptedHadamard {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (xz : Bool × Bool) (a b : Report v) (r s : Ref) :
    reportDensity (decodeBell v π p q)
      (encryptedBell v π p q (hadamardMagicInput v π k ψ)) xz (a, r) (b, s) =
      let k' := absorbLogicalFrame π k xz.1 xz.2
      let φ o t := ∑ d, hadamard o d * ψ d t
      (4 : ℂ)⁻¹ * (encrypt π k' (encodeWithTraps v φ) a r *
        star (encrypt π k' (encodeWithTraps v φ) b s)) := by
  let φ (o : Bool) (t : Ref) := ∑ d, hadamard o d * ψ d t
  let k' := absorbLogicalFrame π k xz.1 xz.2
  let e := (if xz.1 && xz.2 then (-1 : ℂ) else 1)
  let f := sign (k.z ⬝ᵥ logicalPhysicalMask π xz.1)
  have hBranch (o : Bool) (t : Ref) :
      (∑ d, hadamard xz.1 d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o (xor d xz.2) * ψ d t)) =
        ((2 : ℂ)⁻¹ * e) * logicalFrame xz.1 xz.2 φ o t :=
    logicalBell_hadamardResource ψ xz.1 xz.2 o t
  have h := reportDensity_encryptedBell_resource v π p q k hadamard ψ xz a b r s
  change reportDensity (decodeBell v π p q)
      (encryptedBell v π p q (hadamardMagicInput v π k ψ)) xz (a, r) (b, s) = _ at h
  rw [h]
  dsimp only
  simp only [hBranch, encrypt_encoded_scale, encrypt_encodeWithTraps_frame]
  have he : e = 1 ∨ e = -1 := by
    by_cases h : xz.1 && xz.2 <;> simp [e, h]
  have hf : f = 1 ∨ f = -1 := by
    by_cases h : k.z ⬝ᵥ logicalPhysicalMask π xz.1 = 0 <;> simp [f, sign, h]
  change (2 : ℂ)⁻¹ * e * (f * encrypt π k' (encodeWithTraps v φ) a r) *
      star ((2 : ℂ)⁻¹ * e * (f * encrypt π k' (encodeWithTraps v φ) b s)) = _
  rcases he with he | he <;> rcases hf with hf | hf <;>
    simp only [he, hf, star_mul, star_inv₀, star_ofNat, star_one, star_neg] <;> ring

end QSampVerif.TrapCode
