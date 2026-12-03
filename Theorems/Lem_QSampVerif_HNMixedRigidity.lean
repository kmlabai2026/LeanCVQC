import Theorems.Lem_QSampVerif_HNMixedParityDecomposition

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def mixedAxisWord (axes : Fin 9 → Axis) (a : Qubits 9) : ExtendedPauli 9 :=
  testedParityGroupProduct (mixedBasisTestedParities axes a)

noncomputable def mixedRigidityLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  12 * parityWordLoss bits ε η 5 + 4 * mixedBasisDecompositionLoss bits ε η 5

/-- The measured mixed basis parities intertwine the same signed dilation
as the pure basis parities, for every axis choice and first question. -/
theorem sourceMixedParity_rigidity_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (axes : Fin 9 → Axis) (a : Qubits 9) :
    let V := sourceSignedDilation B j
    refMass (sourceQuestionDensity S κ L first prep q)
      (V *ₘ mixedParityMatrix B axes a - minusSectorAction (mixedAxisWord axes a) *ₘ V) ≤ mixedRigidityLoss bits ε η := by
  let xs := mixedBasisTestedParities axes a
  let f := compiledPauliMatrix B j
  let g := mixedAxisWord axes a
  let M := mixedParityMatrix B axes a
  let P := largeParityProduct B (xs.map TestedParity.factor)
  let V := sourceSignedDilation B j
  let E := sourceQuestionError S κ L first prep q
  let rLoss := parityWordLoss bits ε η 5
  let dLoss := mixedBasisDecompositionLoss bits ε η 5
  have hLen : xs.length ≤ 5 := by change 5 ≤ 5; decide
  have hWords := testedParityWord_bounds_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j xs hLen
  have hProd : E (f g - P) ≤ rLoss := hWords.1
  have hMul (h : ExtendedPauli 9) : E (f h * f g - f (h * g)) ≤ 4 * rLoss := hWords.2 h
  have hNative : mixedParityProduct B axes xs = M := (mixedParityProduct_xor B axes xs).trans
    (congrArg (mixedParityMatrix B axes) (mixedBasisTestedParities_mask axes a))
  have hd : E (mixedParityProduct B axes xs - P) ≤ dLoss :=
    mixedParityProduct_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hOut q hFit axes xs hLen (mixedBasisTestedParities_align axes a)
  rw [hNative] at hd
  have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
  have hdiff : E (f g - M) ≤ 2 * (rLoss + dLoss) := by
    have h := sourceQuestionError_add_le S κ L first prep q (f g - P) (-(M - P))
    change E ((f g - P) + -(M - P)) ≤ 2 * E (f g - P) + 2 * E (-(M - P)) at h
    rw [hNeg] at h
    rw [show f g - M = (f g - P) + -(M - P) by abel]
    linarith only [h, hProd, hd]
  have h := sourceSignedDilation_measured_intertwining_le S κ L first B prep q j g M (4 * rLoss) (2 * (rLoss + dLoss))
    hMul hdiff
  change refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ M - minusSectorAction g *ₘ V) ≤
    12 * rLoss + 4 * dLoss
  exact h.trans (le_of_eq (by ring))

end QSampVerif.HNTest
