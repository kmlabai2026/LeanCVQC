import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterCuts
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalPads

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 9600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private def terminalCharacterPauli (ν : MBQCOriginalKeyCharacter) : Matrix Bool Bool ℂ :=
  anglePauli (ν.2.val : ZMod 8) (decide (equatorParity ν.1 = 1))

private theorem terminalCharacterPauli_gauge (ν : MBQCOriginalKeyCharacter) (x z : ZMod 2) :
    terminalCharacterPauli ν * measurementPauliPad x z * terminalCharacterPauli ν =
      PauliBinary.sign (ν.2*x + equatorParity ν.1*z) • measurementPauliPad x z := by
  let a : ZMod 8 := ν.2.val
  let b := decide (equatorParity ν.1 = 1)
  have h := anglePauli_gauge a b x z
  have hParity : equatorParity a = ν.2 := by
    have hb : ∀ x : ZMod 2, equatorParity (x.val : ZMod 8) = x := by decide
    exact hb ν.2
  have hBranch : (if b then PauliBinary.sign z else 1) = PauliBinary.sign (equatorParity ν.1*z) := by
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) (equatorParity ν.1) with hp | hp
    · simp [b,hp,PauliBinary.sign_zero]
    · simp [b,hp]
  rw [hParity,hBranch,← PauliBinary.sign_add] at h
  exact h

/-- Lift the terminal source-character gauges to the full original
padded row bank, carrying its exact original spectator register. -/
def mbqcOriginalTerminalCharacterGauge {I S : Type*} [Fintype I] [DecidableEq S]
    (characters : I → MBQCOriginalKeyCharacter) : Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ :=
  rowTensor (fun i => terminalCharacterPauli (characters i)) ⊗ₖ (1 : Matrix S S ℂ)

/-- The original terminal gauge is a joint unitary on exactly the
character-bearing physical output rows. The spectator is untouched. -/
theorem mbqcOriginalTerminalCharacterGauge_isometry {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (characters : I → MBQCOriginalKeyCharacter) :
    let U := mbqcOriginalTerminalCharacterGauge (S := S) characters
    Uᴴ * U = 1 := by
  intro U
  let Q (i : I) := terminalCharacterPauli (characters i)
  have hAdj : (rowTensor Q)ᴴ = rowTensor (fun i => (Q i)ᴴ) := by
    ext x y
    simp only [rowTensor,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]
  have hLocal (i : I) : (Q i)ᴴ * Q i = 1 := anglePauli_unitary _ _
  change (rowTensor Q ⊗ₖ (1 : Matrix S S ℂ))ᴴ * (rowTensor Q ⊗ₖ (1 : Matrix S S ℂ)) = _
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hAdj,rowTensor_mul]
  simp only [Matrix.one_mul,hLocal,rowTensor_one,Matrix.one_kronecker_one]

/-- In every fixed public terminal correction branch all remaining
source-key characters leave the private key as one outer phase and one
common unitary terminal gauge on both sides of the binary pad. -/
theorem mbqcOriginalTerminalBank_absorbCharacters {I S A O : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (characters : I → MBQCOriginalKeyCharacter) (key : I → Key)
    (aux : Matrix S S ℂ) (G : Matrix O ((I → Bool) × S) ℂ) (L : Matrix ((I → Bool) × S) A ℂ) :
    let τ := fun i => downgradeCommand (key i).1 (key i).2
    let p := fun i => ((key i).1, downgradePhase (key i).1 (key i).2)
    let pad := mbqcOriginalTerminalBankPauli p aux
    let c := ∏ i, equatorCharacter (characters i).1 (-(τ i).val)
    let Q := mbqcOriginalTerminalCharacterGauge (S := S) characters
    mbqcOriginalLiveCharacters characters key • (G * pad * L) = (c • (G * Q)) * pad * (Q * L) := by
  intro τ p pad c Q
  let z (i : I) := PauliBinary.sign ((characters i).2 * (p i).1 + equatorParity (characters i).1 * (p i).2)
  have hχ : mbqcOriginalLiveCharacters characters key = c * ∏ i, z i := by
    unfold mbqcOriginalLiveCharacters
    simp_rw [show ∀ i : I, mbqcOriginalKeyCharacter (characters i) (key i) =
      equatorCharacter (characters i).1 (-(τ i).val) * z i from
        fun i => mbqcOriginalKeyCharacter_terminal (characters i) (key i).1 (key i).2]
    exact Finset.prod_mul_distrib
  have hGauge : Q * pad * Q = (∏ i, z i) • pad := by
    change (rowTensor (fun i => terminalCharacterPauli (characters i)) ⊗ₖ (1 : Matrix S S ℂ)) *
      (rowTensor (fun i => measurementPauliPad (p i).1 (p i).2) ⊗ₖ aux) *
      (rowTensor (fun i => terminalCharacterPauli (characters i)) ⊗ₖ (1 : Matrix S S ℂ)) = _
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,rowTensor_mul,rowTensor_mul]
    simp only [terminalCharacterPauli_gauge,z,rowTensor_smul,Matrix.smul_kronecker]
    rfl
  rw [hχ,Matrix.smul_mul,Matrix.smul_mul]
  have hReorder : G * Q * pad * (Q * L) = G * (Q * pad * Q) * L := by simp only [Matrix.mul_assoc]
  rw [hReorder,hGauge,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

end

end QSampVerif
