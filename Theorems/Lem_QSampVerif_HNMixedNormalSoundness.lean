import Theorems.Lem_QSampVerif_HNMixedPauliNormalForms
import Theorems.Lem_QSampVerif_HNConjugationMixedProducts
import Theorems.Lem_QSampVerif_HNConjugationPureProducts

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- One native difference-hiding budget for the source conjugation and
the extended-Pauli normal-form rewrites. -/
def groupProductGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  largeConjugationGateBudget B + mixedNormalGateBudget B

theorem mixedNormalGateBudget_le_groupProduct {n : ℕ} (B : RoundStep n) :
    mixedNormalGateBudget B ≤ groupProductGateBudget B := Nat.le_add_left _ _

theorem conjugationGateBudget_le_groupProduct {n : ℕ} (B : RoundStep n) :
    conjugationGateBudget B ≤ groupProductGateBudget B :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

/-- Both mixed normal forms in Lemma 4.19, pointwise from the sampled score
and the literal native conjugation comparisons. -/
theorem mixedNormalForms_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a b : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    E (mixedGXNormalDefect B j a b) ≤ 85515776 * δ + 16623680 * η ∧
      E (mixedGYNormalDefect B j a b) ≤ 106694773760 * δ + 25722057616 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let e := coordinateMask j
  let C := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
  have hGX : E (mixedGXDefect B a b) ≤ 11487616 * δ + 2774864 * η := by
    have h := conjugationGX_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (Nat.le_add_right _ _)) hComb wire hOut q hFit a b
    have hu : mixedParityDifference a b = remainderMask a b := by
      funext i
      exact Bool.and_comm _ _
    have hv : mixedParityIntersection a b = overlapMask a b := by
      funext i
      exact Bool.and_comm _ _
    simpa only [mixedGXDefect, hu, hv, E, δ] using h
  have hYX : E C ≤ 68910784 * δ + 16644672 * η :=
    conjugationYX_FG_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (conjugationGateBudget_le_groupProduct B)) hComb wire hOut q hFit e
  have hx : E (mixedGXNormalDefect B j a b) ≤ 4 * E (mixedGXDefect B a b) + 39565312 * δ + 5524224 * η :=
    mixedGXNormal_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit j a b
  have hy : E (mixedGYNormalDefect B j a b) ≤
      32 * E (mixedGXDefect B a b) + 1536 * E C + 480205824 * δ + 67045776 * η :=
    mixedGYNormal_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit j a b
  exact ⟨by linarith only [hx, hGX], by linarith only [hy, hGX, hYX]⟩

end QSampVerif.HNTest
