import Theorems.Lem_QSampVerif_NativeQPIPTensorFusion

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical Kronecker

noncomputable section

theorem ciphertextAuxAttach_isometry {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    (aux : R → ℂ) (hAux : bornWeight aux = 1) :
    (ciphertextAuxAttach A aux)ᴴ * ciphertextAuxAttach A aux = 1 := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,ciphertextAuxAttach,Matrix.of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst b
      simp only [if_true, Matrix.one_apply_eq]
      have hv (r : R) : star (aux r) * aux r = (‖aux r‖ ^ 2 : ℝ) := by
        rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl (fun r _ => hv r), ← Complex.ofReal_sum, ← bornWeight,hAux,Complex.ofReal_one]
    · simp [h]
  · intro i _ hi
    simp [hi]
  · simp

/-- Every vector in the normalized ciphertext coefficient space is
realized by an operator on the original encrypted input and fixed auxiliary
state. Its exact reference mass is the squared norm of that vector. -/
theorem ciphertextCoefficients_exists_reference {A B R : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype B] [Fintype R] (aux : R → ℂ) (hAux : bornWeight aux = 1) (v : B × A → ℂ) :
    let η := (Fintype.card A : ℝ)⁻¹
    let w : ℂ := Real.sqrt η
    ∃ K : Matrix B (A × R) ℂ, w • ciphertextCoefficients (K * ciphertextAuxAttach A aux) = v ∧
      refMass (((η : ℂ) • (1 : Matrix A A ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux)) K = bornWeight v := by
  let η := (Fintype.card A : ℝ)⁻¹
  let w : ℂ := Real.sqrt η
  let V : Matrix B A ℂ := Matrix.of fun b a => v (b,a)
  let K := (w⁻¹ • V) * (ciphertextAuxAttach A aux)ᴴ
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos_of_pos (by unfold η; positivity)))
  have h : w • ciphertextCoefficients (K * ciphertextAuxAttach A aux) = v := by
    dsimp only [K]
    rw [Matrix.mul_assoc,ciphertextAuxAttach_isometry aux hAux,Matrix.mul_one]
    funext x
    simp [ciphertextCoefficients,V,smul_eq_mul,hw]
  refine ⟨K,h,?_⟩
  have hMass := ciphertextCoefficients_aux_reference K aux
  change bornWeight (w • ciphertextCoefficients (K * ciphertextAuxAttach A aux)) = _ at hMass
  rw [h] at hMass
  exact hMass.symm

end

end QSampVerif.NativeFixedTranscript
