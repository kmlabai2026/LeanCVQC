import Theorems.Lem_QSampVerif_HNParityWordRigidity

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def parityWordLoss (bits : ℕ) (ε η : ℝ) (count : ℕ) : ℝ :=
  (4 : ℝ)^count * (pureRigidityLoss bits ε η + (32 * sourceLocalLoss bits ε η + 12 * η))

/-- The measured word and its group product have both the necessary
operator approximation and the right-multiplication estimate. -/
theorem testedParityWord_bounds_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (xs : List TestedParity) (hLen : xs.length ≤ 5) :
    let f := compiledPauliMatrix B j
    let E := sourceQuestionError S κ L first prep q
    let g := testedParityGroupProduct xs
    let P := largeParityProduct B (xs.map TestedParity.factor)
    let loss := parityWordLoss bits ε η xs.length
    E (f g - P) ≤ loss ∧ (∀ h, E (f h * f g - f (h * g)) ≤ 4 * loss) := by
  let f := compiledPauliMatrix B j
  let E := sourceQuestionError S κ L first prep q
  let g := testedParityGroupProduct xs
  let P := largeParityProduct B (xs.map TestedParity.factor)
  let loss := parityWordLoss bits ε η xs.length
  have hProd (h : ExtendedPauli 9) : E (f h * P - f (h * g)) ≤ loss :=
    testedParityProduct_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
      wire hOut q hFit j h xs hLen
  have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
  have hApp : E (f g - P) ≤ loss := by
    have h := hProd 1
    have hOne : f 1 = 1 := compiledPauliMatrix_one B j
    rw [hOne, Matrix.one_mul, one_mul] at h
    rwa [← neg_sub P (f g), hNeg]
  refine ⟨hApp, fun h => ?_⟩
  let D := f h * (f g - P)
  let A := f h * P - f (h * g)
  have hEq : f h * f g - f (h * g) = D + A := by unfold D A; simp only [Matrix.mul_sub]; abel
  have hD : E D = E (f g - P) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (compiledPauliMatrix_isometry B j h)
  have ht : E (D + A) ≤ 2 * E D + 2 * E A := sourceQuestionError_add_le _ _ _ _ _ _ _ _
  have hA : E A ≤ loss := hProd h
  change E (f h * f g - f (h * g)) ≤ 4 * loss
  rw [hEq]
  linarith only [ht, hD, hApp, hA]

end QSampVerif.HNTest
