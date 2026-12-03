import Theorems.Lem_QSampVerif_HNMagicSquareHiding

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private noncomputable def cellMatrix {n : ℕ} (B : RoundStep n) (a b : Small 9) (i j : Fin 3) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  smallAnswerMatrix B (magicLineTrial a b false i j).second

private theorem magicLineMatrix_row {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (i : Fin 3) (e : Equiv.Perm (Fin 3)) :
    magicLineMatrix B a b false i e =
      cellMatrix B a b i (e 0) * cellMatrix B a b i (e 1) - cellMatrix B a b i (e 2) := by
  simp [magicLineMatrix, cellMatrix, answerSign]

private theorem magicLineMatrix_column {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (j : Fin 3) (e : Equiv.Perm (Fin 3)) :
    magicLineMatrix B a b true j e =
      cellMatrix B a b (e 0) j * cellMatrix B a b (e 1) j - answerSign (j == 2) • cellMatrix B a b (e 2) j := by
  simp only [magicLineMatrix, Bool.true_and, ← magicLineTrial_second_row_col, cellMatrix]

private theorem sourceQuestionError_neg {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (D : Matrix (Qubits n) (Qubits n) ℂ) :
    sourceQuestionError S κ L first prep q (-D) = sourceQuestionError S κ L first prep q D := by
  simp only [sourceQuestionError, Matrix.neg_mulVec, bornWeight, Pi.neg_apply, norm_neg]

/-- The literal compiled Magic Square comparisons bound the anticommutator
of the two source observables on every framed first question. -/
theorem magicSquare_anticommutator_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (a b : Small 9) (i : Fin n) (hOut : 0 < B.outW.length) (q : Question 9)
    (hFit : q.jointSize ≤ 3) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hLoss : ∀ c l j, magicTrialLoss S κ L first B prep a b c l j decode ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η) :
    let U := smallAnswerMatrix B (.small (.small a))
    let V := smallAnswerMatrix B (.small (.small b))
    sourceQuestionError S κ L first prep q (U * V + V * U) ≤ 5184 * ε + 704 * η := by
  let M := cellMatrix B a b
  let E := sourceQuestionError S κ L first prep q
  let s := Equiv.swap (1 : Fin 3) 2
  let t := Equiv.swap (0 : Fin 3) 2
  let r := Equiv.refl (Fin 3)
  have hs₀ : s 0 = 0 := by decide
  have hs₁ : s 1 = 2 := by decide
  have hs₂ : s 2 = 1 := by decide
  have ht₀ : t 0 = 2 := by decide
  have ht₁ : t 1 = 1 := by decide
  have ht₂ : t 2 = 0 := by decide
  have h₁ := magicLine_error_insert_le S κ L first B prep a b false false 0 1 0 s i hOut q hFit decode ε η
    (hLoss false 0) (hLoss false 1 0) hHide
  have h₂ := magicLine_error_le S κ L first B prep a b false 1 t i hOut q hFit decode ε η (hLoss false 1) hHide
  have h₃ := magicLine_error_insert_le S κ L first B prep a b true false 2 1 1 r i hOut q hFit decode ε η
    (hLoss true 2) (hLoss false 1 1) hHide
  have h₄ := magicLine_error_insert_le S κ L first B prep a b true false 0 0 1 s i hOut q hFit decode ε η
    (hLoss true 0) (hLoss false 0 1) hHide
  have h₅ := magicLine_error_le S κ L first B prep a b true 1 t i hOut q hFit decode ε η (hLoss true 1) hHide
  have h₆ := magicLine_error_insert_le S κ L first B prep a b false false 2 1 1 r i hOut q hFit decode ε η
    (hLoss false 2) (hLoss false 1 1) hHide
  rw [magicLineMatrix_row, hs₀, hs₁, hs₂] at h₁
  rw [magicLineMatrix_row, ht₀, ht₁, ht₂] at h₂
  rw [magicLineMatrix_column] at h₃ h₄ h₅
  rw [hs₀, hs₁, hs₂] at h₄
  rw [ht₀, ht₁, ht₂] at h₅
  rw [magicLineMatrix_row] at h₆
  have he₁ : E ((M 0 1 - M 0 0 * M 0 2) * M 1 0) ≤ 136 * ε + 20 * η := by
    change E ((M 0 0 * M 0 2 - M 0 1) * M 1 0) ≤ _ at h₁
    simpa only [← neg_sub (M 0 0 * M 0 2) (M 0 1), Matrix.neg_mul, E, sourceQuestionError_neg] using h₁
  have he₂ : E (M 1 0 - M 1 2 * M 1 1) ≤ 52 * ε + 4 * η := by
    change E (M 1 2 * M 1 1 - M 1 0) ≤ _ at h₂
    simpa only [← neg_sub (M 1 2 * M 1 1) (M 1 0), E, sourceQuestionError_neg] using h₂
  have hsOne (j : Fin 3) (h : j ≠ 2) : answerSign (j == 2) = 1 := by
    simp [answerSign, h]
  rw [show answerSign ((2 : Fin 3) == 2) = -1 from rfl, neg_one_smul, sub_neg_eq_add] at h₃
  have he₃ : E ((M 0 2 * M 1 2 + M 2 2) * M 1 1) ≤ 136 * ε + 20 * η := h₃
  rw [hsOne 0 (by decide), one_smul] at h₄
  have he₄ : E ((M 1 0 - M 0 0 * M 2 0) * M 0 1) ≤ 136 * ε + 20 * η := by
    change E ((M 0 0 * M 2 0 - M 1 0) * M 0 1) ≤ _ at h₄
    simpa only [← neg_sub (M 0 0 * M 2 0) (M 1 0), Matrix.neg_mul, E, sourceQuestionError_neg] using h₄
  rw [hsOne 1 (by decide), one_smul] at h₅
  have he₅ : E (M 0 1 - M 2 1 * M 1 1) ≤ 52 * ε + 4 * η := by
    change E (M 2 1 * M 1 1 - M 0 1) ≤ _ at h₅
    simpa only [← neg_sub (M 2 1 * M 1 1) (M 0 1), E, sourceQuestionError_neg] using h₅
  have he₆ : E ((M 2 0 * M 2 1 - M 2 2) * M 1 1) ≤ 136 * ε + 20 * η := h₆
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  have hIso (x y : Fin 3) : (M x y)ᴴ * M x y = 1 := smallAnswerMatrix_isometry _ _
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := R)) fun u _ =>
    magicSquare_anticommutator_le M hIso (φ u)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Matrix.mulVec_mulVec] at hSum
  change E (M 0 1 * M 1 0 + M 1 0 * M 0 1) ≤ 8 * (
    (E ((M 0 1 - M 0 0 * M 0 2) * M 1 0) + E (M 1 0 - M 1 2 * M 1 1) +
      E ((M 0 2 * M 1 2 + M 2 2) * M 1 1)) +
    (E ((M 1 0 - M 0 0 * M 2 0) * M 0 1) + E (M 0 1 - M 2 1 * M 1 1) +
      E ((M 2 0 * M 2 1 - M 2 2) * M 1 1))) at hSum
  change E (M 0 1 * M 1 0 + M 1 0 * M 0 1) ≤ 5184 * ε + 704 * η
  linarith

/-- The reduction for the literal source uses only IND-CPA against native
strategies bounded by the stated polynomial in the public lengths. -/
theorem nativeMagicSquare_anticommutator {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ {n : ℕ} (κ L : ℕ) (first B : RoundStep n) (hIn : first.inW.Nodup) (prep : Layered n)
        (a b : Small 9) (i : Fin n) (hOut : 0 < B.outW.length)
        (q : Question 9) (hFit : q.jointSize ≤ 3) (decode : RSPFirstDecoder) (ε σ η : ℝ),
        let ℓ := Question.frameWidth 9
        let K := keyCap.eval (κ + L)
        let C := cipherCap.eval (κ + L)
        (forgottenDifferencePacketSizeBound first K C (2 * ℓ + 1) (numInstr prep) (magicSquareGateBudget B) : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        (∀ c l j, magicTrialLoss S κ L first B prep a b c l j decode ≤ ε) →
        let U := smallAnswerMatrix B (.small (.small a))
        let V := smallAnswerMatrix B (.small (.small b))
        sourceQuestionError S κ L first prep q (U * V + V * U) ≤ 5184 * ε + 704 * η := by
  obtain ⟨keyCap, cipherCap, hHide⟩ := nativeSourceQuestion_hiding hS
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L first B hIn prep a b i hOut q hFit decode ε σ η
  dsimp only
  intro hSize hSecure hLoss
  exact magicSquare_anticommutator_of_hiding S κ L first B prep a b i hOut q hFit decode ε η hLoss
    (hHide κ L first hIn prep (magicSquareGateBudget B) σ η hSize hSecure)

end QSampVerif.HNTest
