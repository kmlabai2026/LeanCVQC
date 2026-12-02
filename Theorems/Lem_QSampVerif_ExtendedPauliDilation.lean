import Definitions.QSampVerif_ExtendedPauli
import Theorems.Lem_QSampVerif_RegularRepresentationStability

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open scoped Matrix

theorem central_mul_coords {n : ℕ} (g : ExtendedPauli n) (p : ZMod 4) :
    g * central n p = ⟨g.phase + p, g.word⟩ := by
  apply ExtendedPauli.ext
  · simp [central, ExtendedPauliLetter.phaseTwist_identity]
  · funext i
    simp [central, ExtendedPauliLetter.product_identity]

theorem central_two_squared (n : ℕ) : central n 2 * central n 2 = 1 := by
  rw [central_mul]
  rfl

private theorem I_pow_add_two (p : ZMod 4) :
    Complex.I ^ (p + 2).val = -(Complex.I ^ p.val) := by
  have h₄ : Complex.I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [ZMod.val_add]
  change Complex.I ^ ((p.val + 2) % 4) = _
  rw [← pow_eq_pow_mod (p.val + 2) h₄, pow_add, Complex.I_sq, mul_neg_one]

/-- Extend candidate words by their fixed scalar phases. No multiplication
assumption on the unphased candidate words is needed. -/
noncomputable def phaseExtend {n : ℕ} {A : Type*} (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ)
    (g : ExtendedPauli n) : Matrix A A ℂ :=
  (Complex.I ^ g.phase.val) • f g.word

theorem phaseExtend_sign {n : ℕ} {A : Type*} (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ)
    (g : ExtendedPauli n) : phaseExtend f (g * central n 2) = -phaseExtend f g := by
  rw [central_mul_coords]
  simp only [phaseExtend, I_pow_add_two, neg_smul]

private theorem phaseExtend_isometry {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ) (hf : ∀ w, (f w)ᴴ * f w = 1)
    (g : ExtendedPauli n) : (phaseExtend f g)ᴴ * phaseExtend f g = 1 := by
  let c := Complex.I ^ g.phase.val
  have hNorm : ‖c‖ = 1 := by simp [c]
  have hOne : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm]
    norm_num
  change (c • f g.word)ᴴ * (c • f g.word) = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hOne, hf, one_smul]

/-- The checked stability isometry has its image entirely in the sector with
the physical Pauli sign. The same isometry works for every input state. -/
theorem phaseExtendedDilation {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ) (hf : ∀ w, (f w)ᴴ * f w = 1) :
    let V := groupDilation (phaseExtend f)
    let P := groupDilationMinusSector (central n 2)
    Vᴴ * V = 1 ∧ P * V = V ∧ Pᴴ = P ∧ P * P = P := by
  refine ⟨groupDilation_isometry _ (phaseExtend_isometry f hf),
    groupDilationMinusSector_fixes _ _ (phaseExtend_sign f), ?_, ?_⟩
  · exact groupDilationMinusSector_adjoint _ (central_two_squared n)
  · exact groupDilationMinusSector_square _ (central_two_squared n)

end QSampVerif.ExtendedPauli
