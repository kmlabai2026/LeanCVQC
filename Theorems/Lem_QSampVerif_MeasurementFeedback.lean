import Theorems.Lem_QSampVerif_DistillationRetainedReport
import Theorems.Lem_QSampVerif_Teleportation

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate

/-- The surviving pad before the decoded outcome's key update. -/
noncomputable def survivingPadBeforeFeedback (s β : ZMod 2) (a : ZMod 8) : Matrix Bool Bool ℂ :=
  padXT (s - β) (equatorPadExponent β a)

theorem survivingPadBeforeFeedback_eq (s β : ZMod 2) (a : ZMod 8) :
    let old := (teleportOutputKeyEquiv β).symm (s, a)
    survivingPadBeforeFeedback s β a = padXT old.1 old.2 := rfl

/-- The phase in the exact inverse of the teleportation key update. -/
noncomputable def feedbackPhase (β : ZMod 2) (a : ZMod 8) : ℂ :=
  eighthRoot ^ (-(β.val : ZMod 8) * a).val

theorem norm_feedbackPhase (β : ZMod 2) (a : ZMod 8) : ‖feedbackPhase β a‖ = 1 := by
  simp [feedbackPhase, norm_pow, eighthRoot_norm]

/-- Inverting the surviving-key update gives the new pad followed by the plaintext
feedback X, with one common phase per decoded outcome. -/
theorem survivingPadBeforeFeedback_correct (s β : ZMod 2) (a : ZMod 8) :
    survivingPadBeforeFeedback s β a = feedbackPhase β a • (padXT s a * pauliX ^ β.val) := by
  have hBit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases hBit β with rfl | rfl
  · simp [survivingPadBeforeFeedback, feedbackPhase, equatorPadExponent]
  · have hX : pauliX * pauliX = 1 := by
      ext i j
      cases i <;> cases j <;> simp [pauliX, Matrix.mul_apply]
    have hFlip : pauliX ^ (s - 1).val = pauliX ^ s.val * pauliX := by
      rcases hBit s with rfl | rfl <;> simp [show (0 : ZMod 2) - 1 = 1 by decide, ZMod.val_one, hX]
    have hPhase : eighthRoot ^ (-a).val * eighthRoot ^ a.val = 1 := by
      rw [← eighthRoot_pow_add, neg_add_cancel, ZMod.val_zero, pow_zero]
    have hComm : gateT ^ a.val * pauliX = eighthRoot ^ a.val • (pauliX * gateT ^ (-a).val) := by
      simpa only [ZMod.val_zero, pow_zero, Matrix.mul_one, zero_sub] using gateT_mul_pauliX_phase a 0
    simp only [survivingPadBeforeFeedback, feedbackPhase, equatorPadExponent, ZMod.val_one,
      Nat.cast_one, one_ne_zero, if_false, neg_one_mul, padXT, pow_one]
    rw [hFlip, Matrix.mul_assoc (pauliX ^ s.val) (gateT ^ a.val), hComm, Matrix.mul_smul,
      smul_smul, hPhase, one_smul, Matrix.mul_assoc]

private abbrev TeleportationReport := Fin 1 → ZMod 2

/-- The Section 13 measurement identity before forgetting the decoded outcome.
The raw report stays in the output of each attack. Both sides of a coherent term use
the exact inverse pad update and the same temporary decoded outcome. -/
theorem teleportation_retainedReport_cross {R B C : Type*} [Fintype R] [DecidableEq R]
    (M : Matrix (TeleportationReport × B) (TeleportationReport × (Bool × R)) ℂ)
    (N : Matrix (TeleportationReport × C) (TeleportationReport × (Bool × R)) ℂ)
    (τ : Matrix (TeleportationReport × (Bool × R)) (TeleportationReport × (Bool × R)) ℂ)
    (s : ZMod 2) (a : ZMod 8) (otherPad : Matrix R R ℂ) (accepted : Finset TeleportationReport) :
    let oldPad (y : TeleportationReport) := (1 : Matrix TeleportationReport TeleportationReport ℂ) ⊗ₖ
      (survivingPadBeforeFeedback s (y 0) a ⊗ₖ otherPad)
    let updated (y : TeleportationReport) := (1 : Matrix TeleportationReport TeleportationReport ℂ) ⊗ₖ
      ((padXT s a * pauliX ^ (y 0).val) ⊗ₖ otherPad)
    (Fintype.card (TeleportationReport × TeleportationReport) : ℂ)⁻¹ •
      (∑ p : TeleportationReport × TeleportationReport, ∑ y ∈ accepted,
        (Distillation.retainedPaddedBranch M y p * oldPad y) * τ *
          (Distillation.retainedPaddedBranch N y p * oldPad y)ᴴ) =
      ∑ q : TeleportationReport × TeleportationReport, ∑ y ∈ accepted,
        (Distillation.retainedDecodedPauliBranch (Distillation.measuredPauliCoeff M) y q * updated y) * τ *
          (Distillation.retainedDecodedPauliBranch (Distillation.measuredPauliCoeff N) y q * updated y)ᴴ := by
  let F (y : TeleportationReport) := (padXT s a * pauliX ^ (y 0).val) ⊗ₖ otherPad
  have hPad (y : TeleportationReport) : (1 : Matrix TeleportationReport TeleportationReport ℂ) ⊗ₖ
      (survivingPadBeforeFeedback s (y 0) a ⊗ₖ otherPad) =
        feedbackPhase (y 0) a • ((1 : Matrix TeleportationReport TeleportationReport ℂ) ⊗ₖ F y) := by
    rw [survivingPadBeforeFeedback_correct, Matrix.smul_kronecker, Matrix.kronecker_smul]
  dsimp only
  simp_rw [hPad]
  exact Distillation.retainedReport_cross_feedback M N τ F (fun y => feedbackPhase (y 0) a)
    (fun y => norm_feedbackPhase (y 0) a) accepted

end QSampVerif
