import Theorems.Lem_QSampVerif_ExtendedPauliSignPhysicalAxes

set_option autoImplicit false
set_option maxRecDepth 2200

namespace QSampVerif.ExtendedPauli

open QAlgorithms PauliBinary
open scoped Matrix

private abbrev Word (k : ℕ) := Fin k → ZMod 2

variable {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
variable (ρ : ExtendedPauli k →* Matrix A A ℂ)
  (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central k 2) = -1)

private noncomputable abbrev E := signFlaggedExtract ρ hAdj hCentral

private theorem bitsOfZMod_single (i : Fin k) :
    bitsOfZMod (Pi.single i 1 : Word k) = axisMask i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [bitsOfZMod, axisMask]
  · simp [bitsOfZMod, axisMask, h]

private theorem binary_alternatives (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private theorem localPauliX_entry (b : Bool) (y : ZMod 2) :
    sourceBranchEntry b pauliX (decide (y = 1)) (!(decide (y = 1))) = 1 := by
  rcases binary_alternatives y with h | h <;> subst y <;> cases b <;> simp [sourceBranchEntry, pauliX]

private theorem localPauliZ_entry (b : Bool) (y : ZMod 2) :
    sourceBranchEntry b pauliZ (decide (y = 1)) (decide (y = 1)) = sign y := by
  rcases binary_alternatives y with h | h <;> subst y <;> cases b <;>
    simp [sourceBranchEntry, pauliZ, PauliBinary.sign]

private theorem localPauliY_entry (b : Bool) (y : ZMod 2) :
    sourceBranchEntry b pauliY (decide (y = 1)) (!(decide (y = 1))) =
      branchPhase b * sign (y + 1) := by
  rcases binary_alternatives y with rfl | rfl
  · cases b <;> norm_num [sourceBranchEntry, pauliY, PauliBinary.sign, branchPhase]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide]
    cases b <;> norm_num [sourceBranchEntry, pauliY, PauliBinary.sign, branchPhase]

/-- The physical X axis acts on just its selected canonical coordinate,
with both the sign-word and conjugation registers held fixed. -/
theorem signFlaggedExtract_X_site (i : Fin k) (s y : Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (E ρ hAdj hCentral).mulVec ((ρ (xWord (axisMask i))).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b pauliX (decide (y i = 1)) (!(decide (y i = 1))) *
        (E ρ hAdj hCentral).mulVec ψ (s, b, y + Pi.single i 1, j) := by
  rw [localPauliX_entry, one_mul, ← bitsOfZMod_single i]
  exact signFlaggedExtract_X ρ hAdj hCentral _ _ _ _ _ _

theorem signFlaggedExtract_Z_site (i : Fin k) (s y : Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (E ρ hAdj hCentral).mulVec ((ρ (zWord (axisMask i))).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b pauliZ (decide (y i = 1)) (decide (y i = 1)) *
        (E ρ hAdj hCentral).mulVec ψ (s, b, y, j) := by
  rw [localPauliZ_entry, ← bitsOfZMod_single i, signFlaggedExtract_Z]
  simp [single_dotProduct]

theorem signFlaggedExtract_Y_site (i : Fin k) (s y : Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (E ρ hAdj hCentral).mulVec
        ((ρ (central k 1 * (xWord (axisMask i) * zWord (axisMask i)))).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b pauliY (decide (y i = 1)) (!(decide (y i = 1))) *
        (E ρ hAdj hCentral).mulVec ψ (s, b, y + Pi.single i 1, j) := by
  rw [localPauliY_entry, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h (z : Word k) : (Pi.single i 1 ⬝ᵥ z) = z i := by simp [single_dotProduct]
  simp only [E]
  rw [signFlaggedExtract_central, ← bitsOfZMod_single i, signFlaggedExtract_X, signFlaggedExtract_Z, h]
  simp [Pi.add_apply, mul_assoc]

theorem signFlaggedExtract_G_site (i : Fin k) (s y : Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (E ρ hAdj hCentral).mulVec ((canonicalGWord ρ hAdj hCentral (axisMask i)).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b sourceAxisG (decide (y i = 1)) (!(decide (y i = 1))) *
        (E ρ hAdj hCentral).mulVec ψ (s, b, y + Pi.single i 1, j) := by
  let e : Word k := Pi.single i 1
  have hMask : bitsOfZMod e = axisMask i := bitsOfZMod_single i
  have hC : canonicalGCoefficient e y b =
      sourceBranchEntry b sourceAxisG (decide (y i = 1)) (!(decide (y i = 1))) := by
    rw [canonicalGCoefficient_eq_physical, Finset.prod_eq_single i]
    · simp [e, bitsOfZMod]
    · intro t _ hti
      simp [e, Pi.single_eq_of_ne hti]
    · simp
  rw [← hMask, ← hC]
  exact signFlaggedExtract_canonicalG ρ hAdj hCentral e s y b j ψ

theorem signFlaggedExtract_F_site (i : Fin k) (s y : Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (E ρ hAdj hCentral).mulVec ((canonicalFWord ρ hAdj hCentral (axisMask i)).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b sourceAxisF (decide (y i = 1)) (!(decide (y i = 1))) *
        (E ρ hAdj hCentral).mulVec ψ (s, b, y + Pi.single i 1, j) := by
  let e : Word k := Pi.single i 1
  have hMask : bitsOfZMod e = axisMask i := bitsOfZMod_single i
  have hC : canonicalFCoefficient e y b =
      sourceBranchEntry b sourceAxisF (decide (y i = 1)) (!(decide (y i = 1))) := by
    rw [canonicalFCoefficient_eq_physical, Finset.prod_eq_single i]
    · simp [e, bitsOfZMod]
    · intro t _ hti
      simp [e, Pi.single_eq_of_ne hti]
    · simp
  rw [← hMask, ← hC]
  exact signFlaggedExtract_canonicalF ρ hAdj hCentral e s y b j ψ

end QSampVerif.ExtendedPauli
