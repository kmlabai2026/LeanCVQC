import Theorems.Lem_QSampVerif_Teleportation
import Definitions.QSampVerif_PauliBinary

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- An eighth-root Fourier character on the private equatorial label. -/
noncomputable def equatorCharacter (ν u : ZMod 8) : ℂ := eighthRoot ^ (ν * u).val

def equatorParity (ν : ZMod 8) : ZMod 2 := (ν.val : ZMod 2)

theorem equatorCharacter_add (ν a b : ZMod 8) :
    equatorCharacter ν (a + b) = equatorCharacter ν a * equatorCharacter ν b := by
  simp only [equatorCharacter, mul_add, eighthRoot_pow_add]

theorem norm_equatorCharacter (ν a : ZMod 8) : ‖equatorCharacter ν a‖ = 1 := by
  simp [equatorCharacter, norm_pow, eighthRoot_norm]

theorem equatorCharacter_four (ν : ZMod 8) (x : ZMod 2) :
    equatorCharacter ν (4 * (x.val : ZMod 8)) = PauliBinary.sign (equatorParity ν * x) := by
  have h : (ν * (4 * (x.val : ZMod 8))).val = if equatorParity ν * x = 0 then 0 else 4 := by
    decide +revert
  rw [equatorCharacter, h]
  by_cases hd : equatorParity ν * x = 0 <;> simp [PauliBinary.sign, hd, eighthRoot_four]

private theorem shift_four_twice (ν : ZMod 8) (x : ZMod 2) :
    equatorCharacter ν (-(4 * (x.val : ZMod 8))) = PauliBinary.sign (equatorParity ν * x) := by
  have h : -(4 * (x.val : ZMod 8)) = 4 * (x.val : ZMod 8) := by decide +revert
  rw [h, equatorCharacter_four]

/-- The ciphertext CZ changes the neighboring equatorial character by the
binary gauge sign on the other wire. -/
theorem equatorCharacter_CZ_update (ν t : ZMod 8) (x y : ZMod 2) :
    equatorCharacter ν (equatorPadExponent x t) =
      equatorCharacter ν (equatorPadExponent x (t + 4 * (y.val : ZMod 8))) *
        PauliBinary.sign (equatorParity ν * y) := by
  have h : equatorPadExponent x t = equatorPadExponent x (t + 4 * (y.val : ZMod 8)) -
      4 * (y.val : ZMod 8) := by decide +revert
  rw [h, sub_eq_add_neg, equatorCharacter_add, shift_four_twice]

/-- The unmasked phase remaining at an output after the public pad-downgrade command. -/
theorem equatorCharacter_downgrade (ν t : ZMod 8) (x : ZMod 2) :
    equatorCharacter ν (equatorPadExponent x t) =
      equatorCharacter ν (-(downgradeCommand x t).val) *
        PauliBinary.sign (equatorParity ν * downgradePhase x t) := by
  have h : equatorPadExponent x t =
      -(downgradeCommand x t).val + 4 * ((downgradePhase x t).val : ZMod 8) := by
    decide +revert
  rw [h, equatorCharacter_add, equatorCharacter_four]

/-- The even and odd parts of the phase at the intended measurement angle. They are
the cosine and the imaginary sine, expressed using the same eighth-root characters. -/
noncomputable def angleComponent (ν γ : ZMod 8) (oddPart : Bool) : ℂ :=
  if oddPart then (equatorCharacter ν γ - equatorCharacter ν (-γ)) / 2
  else (equatorCharacter ν γ + equatorCharacter ν (-γ)) / 2

theorem norm_angleComponent_le_one (ν γ : ZMod 8) (oddPart : Bool) : ‖angleComponent ν γ oddPart‖ ≤ 1 := by
  cases oddPart
  · have h := norm_add_le (equatorCharacter ν γ) (equatorCharacter ν (-γ))
    rw [norm_equatorCharacter, norm_equatorCharacter] at h
    simp only [angleComponent, if_false, Bool.false_eq_true, norm_div, Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
  · have h := norm_sub_le (equatorCharacter ν γ) (equatorCharacter ν (-γ))
    rw [norm_equatorCharacter, norm_equatorCharacter] at h
    simp only [angleComponent, if_true, norm_div, Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith)

private theorem angleComponent_signed (ν γ : ZMod 8) (x : ZMod 2) :
    equatorCharacter ν (equatorPadExponent x γ) =
      angleComponent ν γ false + PauliBinary.sign x * angleComponent ν γ true := by
  by_cases h : x = 0 <;> simp [equatorPadExponent, PauliBinary.sign, angleComponent, h] <;> ring

/-- The public measurement instruction isolates the two possible secret signs. -/
theorem equatorCharacter_measurement (ν γ t : ZMod 8) (x r : ZMod 2) :
    equatorCharacter ν (equatorPadExponent x t) =
      equatorCharacter ν (-teleportInstruction γ x t r) * PauliBinary.sign (equatorParity ν * r) *
        (angleComponent ν γ false + PauliBinary.sign x * angleComponent ν γ true) := by
  have h : equatorPadExponent x t =
      (-teleportInstruction γ x t r + 4 * (r.val : ZMod 8)) + equatorPadExponent x γ := by decide +revert
  rw [h, equatorCharacter_add, equatorCharacter_add, equatorCharacter_four, angleComponent_signed]

/-- The two Pauli insertions used at measurement. Their choice depends on the Fourier
index, so they can be assigned to the copy before any private keys are chosen. -/
def anglePauli (ν : ZMod 8) (oddPart : Bool) : Matrix Bool Bool ℂ :=
  if equatorParity ν = 0 then if oddPart then pauliX else 1
  else if oddPart then pauliY else pauliZ

def measurementPauliPad (r x : ZMod 2) : Matrix Bool Bool ℂ :=
  pauliX ^ r.val * pauliZ ^ x.val

private theorem anglePauli_gauge (ν : ZMod 8) (oddPart : Bool) (r x : ZMod 2) :
    anglePauli ν oddPart * measurementPauliPad r x * anglePauli ν oddPart =
      (PauliBinary.sign (equatorParity ν * r) * (if oddPart then PauliBinary.sign x else 1)) • measurementPauliPad r x := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hParity : equatorParity ν with p
  rcases h p with hp | hp <;> rcases h r with rfl | rfl <;> rcases h x with rfl | rfl <;>
    cases oddPart <;> ext i j <;> cases i <;> cases j <;>
    simp [anglePauli, hParity, hp, measurementPauliPad, PauliBinary.sign, ZMod.val_one,
      pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.I_mul_I]

/-- The selected angle character is absorbed into two local plaintext contributions.
This is the Section 13 identity on arbitrary outer and local operators, with the public
phase assigned to the outer side and the two bounded angle coefficients to the local side. -/
theorem equatorCharacter_absorbed_at_measurement {B C : Type*}
    (ν γ t : ZMod 8) (x r : ZMod 2) (A : Matrix B Bool ℂ) (L : Matrix Bool C ℂ) :
    let P := measurementPauliPad r x
    let κ := equatorCharacter ν (-teleportInstruction γ x t r)
    equatorCharacter ν (equatorPadExponent x t) • (A * P * L) =
      (κ • (A * anglePauli ν false)) * P * (angleComponent ν γ false • (anglePauli ν false * L)) +
      (κ • (A * anglePauli ν true)) * P * (angleComponent ν γ true • (anglePauli ν true * L)) := by
  let P := measurementPauliPad r x
  let κ := equatorCharacter ν (-teleportInstruction γ x t r)
  have hPart (u : Bool) :
      (κ • (A * anglePauli ν u)) * P * (angleComponent ν γ u • (anglePauli ν u * L)) =
        (κ * angleComponent ν γ u * (PauliBinary.sign (equatorParity ν * r) *
          (if u then PauliBinary.sign x else 1))) • (A * P * L) := by
    let Q := anglePauli ν u
    have h := anglePauli_gauge ν u r x
    change Q * P * Q = _ at h
    change (κ • (A * Q)) * P * (angleComponent ν γ u • (Q * L)) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show A * Q * P * (Q * L) = A * (Q * P * Q) * L by simp only [Matrix.mul_assoc],
      h, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  change _ = (κ • (A * anglePauli ν false)) * P * (angleComponent ν γ false • (anglePauli ν false * L)) +
      (κ • (A * anglePauli ν true)) * P * (angleComponent ν γ true • (anglePauli ν true * L))
  rw [hPart false, hPart true, equatorCharacter_measurement, ← add_smul]
  simp only [Bool.false_eq_true, if_false, if_true, mul_one, κ]
  congr 1
  ring

end QSampVerif
