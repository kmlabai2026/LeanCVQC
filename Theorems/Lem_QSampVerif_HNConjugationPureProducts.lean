import Theorems.Lem_QSampVerif_HNConjugationSoundness

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem smallLarge_product_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i j : Fin 3) (a b : Qubits 9) :
    let V := pauliBasisMatrix B (sourceAxes group i) a
    let T := pauliBasisMatrix B (sourceAxes group j) b
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group i), a))))
    let W := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group j), b))))
    sourceQuestionError S κ L first prep q (U * W - V * T) ≤ 160 * sourceLocalLoss bits ε η + 48 * η := by
  let V := pauliBasisMatrix B (sourceAxes group i) a
  let T := pauliBasisMatrix B (sourceAxes group j) b
  let U := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group i), a))))
  let W := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group j), b))))
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  have h₁ : E ((U - V) * T) ≤ 64 * δ + 20 * η :=
    smallLarge_error_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide hOut q hFit group i j a b
  have h₂ : E (W - T) ≤ 16 * δ + 4 * η :=
    smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (by unfold largeParityGateBudget sourceParityGateBudget; omega)) hOut q hFit group j b
  have hIso : Uᴴ * U = 1 := smallAnswerMatrix_isometry _ _
  have h : E ((U - V) * T + U * (W - T)) ≤ 2 * E ((U - V) * T) + 2 * E (U * (W - T)) :=
    sourceQuestionError_add_le S κ L first prep q ((U - V) * T) (U * (W - T))
  have hLeft : E (U * (W - T)) = E (W - T) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
  rw [hLeft] at h
  have he : U * W - V * T = (U - V) * T + U * (W - T) := by noncomm_ring
  change E (U * W - V * T) ≤ _
  rw [he]
  linarith only [h, h₁, h₂]

/-- The literal first two conjugation comparisons imply the YX versus FG
relation for the prover's actual nine-output measurements. -/
theorem conjugationYX_FG_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (conjugationGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (pauliBasisMatrix B Y a * pauliBasisMatrix B X a - pauliBasisMatrix B F a * pauliBasisMatrix B G a) ≤
      68910784 * sourceLocalLoss bits ε η + 16644672 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let U (w : Axis) := smallAnswerMatrix B (.small (.small (.parity (.pure w, a))))
  let V (w : Axis) := pauliBasisMatrix B w a
  have hLarge : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η :=
    hHide.mono (by unfold conjugationGateBudget; omega)
  have hPos : 0 < B.outW.length := by omega
  have hIso (w : Axis) : (U w)ᴴ * U w = 1 := smallAnswerMatrix_isometry _ _
  have hSq (w : Axis) : U w * U w = 1 := B.responseSign_square _ _
  have hRel := conjugationRelations_error_of_score S κ L bits first B prep decode ε η hChsh hScore hHide hComb wire hOut q hFit
  have hGX : E (U G * U X - U Y * U G) ≤ 2871232 * δ + 693512 * η := (hRel 1 a a).1
  have hGY : E (U G * U Y - U Y * U F) ≤ 2871232 * δ + 693512 * η := (hRel 0 a a).2
  have hInsert : E ((U G * U Y - U Y * U F) * U G) ≤ 2 * E (U G * U Y - U Y * U F) + 32 * δ + 12 * η := by
    have h := conjugation_product_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide hPos q hFit
      0 a a [.a, .r] [.r, .b] (by decide) .a
    simp only [conjugationWordMatrix, mul_one] at h
    change E ((U G * U Y - U Y * U F) * U G) ≤ 2 * E (U G * U Y - U Y * U F) + 32 * δ + 12 * η at h
    exact h
  have hSmall : E (U Y * U X - U F * U G) ≤ 17227456 * δ + 4161096 * η := by
    let e₁ := U Y * (U G * (U G * U X - U Y * U G))
    let e₂ := U Y * ((U G * U Y - U Y * U F) * U G)
    have he : U Y * U X - U F * U G = e₁ + e₂ := by
      calc
        _ = U Y * (U G * U G) * U X - (U Y * U Y) * U F * U G := by rw [hSq, hSq, mul_one, one_mul]
        _ = _ := by unfold e₁ e₂; noncomm_ring
    have h₁ : E e₁ = E (U G * U X - U Y * U G) := by
      unfold e₁
      calc
        _ = E (U G * (U G * U X - U Y * U G)) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (hIso Y)
        _ = _ := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (hIso G)
    have h₂ : E e₂ = E ((U G * U Y - U Y * U F) * U G) :=
      sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (hIso Y)
    have hh : E (e₁ + e₂) ≤ 2 * E e₁ + 2 * E e₂ := sourceQuestionError_add_le _ _ _ _ _ _ _ _
    rw [he]
    linarith only [hh, h₁, h₂, hGX, hGY, hInsert]
  let e₁ := V Y * V X - U Y * U X
  let e₂ := U Y * U X - U F * U G
  let e₃ := U F * U G - V F * V G
  have hY : E (U Y * U X - V Y * V X) ≤ 160 * δ + 48 * η :=
    smallLarge_product_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit false 1 0 a a
  have h₁ : E e₁ ≤ 160 * δ + 48 * η := by
    have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
      simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
    change E (V Y * V X - U Y * U X) ≤ _
    rwa [← neg_sub (U Y * U X) (V Y * V X), hNeg]
  have h₂ : E e₂ ≤ 17227456 * δ + 4161096 * η := hSmall
  have h₃ : E e₃ ≤ 160 * δ + 48 * η :=
    smallLarge_product_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit true 1 2 a a
  have hA : E (e₁ + e₂) ≤ 2 * E e₁ + 2 * E e₂ := sourceQuestionError_add_le _ _ _ _ _ _ _ _
  have hB : E (e₁ + e₂ + e₃) ≤ 2 * E (e₁ + e₂) + 2 * E e₃ := sourceQuestionError_add_le _ _ _ _ _ _ _ _
  change E (V Y * V X - V F * V G) ≤ _
  rw [show V Y * V X - V F * V G = e₁ + e₂ + e₃ by unfold e₁ e₂ e₃; abel]
  linarith only [hA, hB, h₁, h₂, h₃]

end QSampVerif.HNTest
