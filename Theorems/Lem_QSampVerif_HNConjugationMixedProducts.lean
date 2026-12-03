import Theorems.Lem_QSampVerif_HNConjugationSoundness
import Theorems.Lem_QSampVerif_HNMixedParityProducts

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def largeConjugationGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  conjugationGateBudget B + 8 * parityFactorBudget B

/-- The third literal conjugation comparison and the mixed-axis parity
test give the native G/X conjugation relation on every pair of masks. -/
theorem conjugationGX_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeConjugationGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (a b : Qubits 9) :
    let u := mixedParityDifference a b
    let v := mixedParityIntersection a b
    sourceQuestionError S κ L first prep q
      (pauliBasisMatrix B G a * pauliBasisMatrix B X b -
        (pauliBasisMatrix B X u * pauliBasisMatrix B Y v) * pauliBasisMatrix B G a) ≤
      11487616 * sourceLocalLoss bits ε η + 2774864 * η := by
  let axes := mixedFromBits X Y a
  let u := mixedParityDifference a b
  let v := mixedParityIntersection a b
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let G' := pauliBasisMatrix B G a
  let X' := pauliBasisMatrix B X b
  let M := mixedParityMatrix B axes b
  let P := pauliBasisMatrix B X u * pauliBasisMatrix B Y v
  let smallG : Question 9 := .small (.small (.parity (.pure G, a)))
  let smallX : Question 9 := .small (.small (.parity (.pure X, b)))
  let smallM : Question 9 := .small (.small (.parity (.mixed axes, b)))
  let sG := smallAnswerMatrix B smallG
  let sX := smallAnswerMatrix B smallX
  let sM := smallAnswerMatrix B smallM
  let budget := largeConjugationGateBudget B
  let factor := parityFactorBudget B
  have hPos : 0 < B.outW.length := by omega
  have hWide : largeParityGateBudget B + 4 * factor ≤ budget := by
    dsimp only [budget, largeConjugationGateBudget, conjugationGateBudget]
    omega
  have hConj : SourceDifferenceHiding S κ L first prep (conjugationGateBudget B) η :=
    hHide.mono (Nat.le_add_right _ _)
  have hLarge : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η := hHide.mono (by omega)
  have hSmall : SourceDifferenceHiding S κ L first prep (sourceParityGateBudget B) η :=
    hLarge.mono (by unfold sourceParityGateBudget largeParityGateBudget; omega)
  have hG : E (sG - G') ≤ 16 * δ + 4 * η :=
    smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore hSmall hOut q hFit true 2 a
  have hX : E (sX - X') ≤ 16 * δ + 4 * η :=
    smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore hSmall hOut q hFit false 0 b
  have hM : E (sM - M) ≤ 16 * δ + 4 * η :=
    mixedSmallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit a b
  have hP : E (M - P) ≤ 160 * δ + 48 * η :=
    mixedXYParity_product_error_of_score S κ L bits first B prep decode ε η hChsh hScore budget hWide hHide hOut q hFit a b
  have hLift (g : Bool) (j : Fin 3) (mask : Qubits 9) (w z : Layered n)
      (D : Matrix (Qubits n) (Qubits n) ℂ) (hRun : ∀ ψ, runLayered w ψ - runLayered z ψ = D *ᵥ ψ)
      (hSize : numInstr w + numInstr z ≤ 3 * factor) :
      E (D * pauliBasisMatrix B (sourceAxes g j) mask) ≤ 2 * E D + 32 * δ + 12 * η := by
    have hLength : numInstr (pauliBasisWord B (sourceAxes g j) mask) ≤ factor := pauliBasisWord_numInstr_le _ _ _
    have hCap : numInstr w + numInstr z + 2 * numInstr (pauliBasisWord B (sourceAxes g j) mask) ≤ budget := by
      dsimp only [budget, largeConjugationGateBudget]
      omega
    exact largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore budget hHide hOut q hFit g j mask w z D hRun hCap
  have hSmallCap (q' : Question 9) : numInstr (smallAnswerWord B q' hPos) ≤ factor := by
    have hh := smallAnswerWord_numInstr_le B q' hPos
    dsimp only [factor, parityFactorBudget]
    omega
  have hCap (axis : Axis) (mask : Qubits 9) : numInstr (pauliBasisWord B axis mask) ≤ factor := pauliBasisWord_numInstr_le _ _ _
  have hMixCap : numInstr (mixedParityWord B axes b) ≤ factor := mixedParityWord_numInstr_le _ _ _
  have hGShift : E ((sG - G') * X') ≤ 2 * E (sG - G') + 32 * δ + 12 * η := hLift false 0 b
    (smallAnswerWord B smallG hPos) (pauliBasisWord B G a) (sG - G')
    (fun z => by rw [smallAnswerWord_run, pauliBasisWord_run, Matrix.sub_mulVec])
    (by have h₁ := hSmallCap smallG; have h₂ := hCap G a; omega)
  have hMShift : E ((sM - M) * G') ≤ 2 * E (sM - M) + 32 * δ + 12 * η := hLift true 2 a
    (smallAnswerWord B smallM hPos) (mixedParityWord B axes b) (sM - M)
    (fun z => by rw [smallAnswerWord_run, mixedParityWord_run, Matrix.sub_mulVec])
    (by have h₁ := hSmallCap smallM; omega)
  have hPShift : E ((M - P) * G') ≤ 2 * E (M - P) + 32 * δ + 12 * η := hLift true 2 a
    (mixedParityWord B axes b) (largeParityProductWord B [(X, u), (Y, v)]) (M - P)
    (fun z => by rw [mixedParityWord_run, largeParityProductWord_run, Matrix.sub_mulVec]; simp only [M, P, largeParityProduct, mul_one])
    (by
      have hh := largeParityProductWord_numInstr_le B [(X, u), (Y, v)]
      change numInstr (largeParityProductWord B [(X, u), (Y, v)]) ≤ 2 * factor at hh
      omega)
  have hAdd (D F : Matrix (Qubits n) (Qubits n) ℂ) : E (D + F) ≤ 2 * E D + 2 * E F :=
    sourceQuestionError_add_le _ _ _ _ _ _ _ _
  have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
  let e₁ := G' * X' - sG * sX
  let e₂ := sG * sX - sM * sG
  let e₃ := sM * sG - M * G'
  let e₄ := (M - P) * G'
  have h₁ : E e₁ ≤ 160 * δ + 48 * η := by
    have he : e₁ = -((sG - G') * X' + sG * (sX - X')) := by unfold e₁; noncomm_ring
    have hIso : sGᴴ * sG = 1 := smallAnswerMatrix_isometry _ _
    have hh := hAdd ((sG - G') * X') (sG * (sX - X'))
    have hLeft : E (sG * (sX - X')) = E (sX - X') := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
    rw [he, hNeg]
    linarith only [hh, hLeft, hGShift, hG, hX]
  have h₂ : E e₂ ≤ 2871232 * δ + 693512 * η :=
    (conjugationRelations_error_of_score S κ L bits first B prep decode ε η hChsh hScore hConj hComb wire hOut q hFit 2 a b).1
  have h₃ : E e₃ ≤ 160 * δ + 48 * η := by
    have he : e₃ = (sM - M) * G' + sM * (sG - G') := by unfold e₃; noncomm_ring
    have hIso : sMᴴ * sM = 1 := smallAnswerMatrix_isometry _ _
    have hh := hAdd ((sM - M) * G') (sM * (sG - G'))
    have hLeft : E (sM * (sG - G')) = E (sG - G') := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
    rw [he]
    linarith only [hh, hLeft, hMShift, hM, hG]
  have h₄ : E e₄ ≤ 352 * δ + 108 * η := by
    change E ((M - P) * G') ≤ _
    linarith only [hPShift, hP]
  change E (G' * X' - P * G') ≤ _
  rw [show G' * X' - P * G' = (e₁ + e₂) + (e₃ + e₄) by unfold e₁ e₂ e₃ e₄; noncomm_ring]
  linarith only [hAdd (e₁ + e₂) (e₃ + e₄), hAdd e₁ e₂, hAdd e₃ e₄, h₁, h₂, h₃, h₄]

end QSampVerif.HNTest
