import Theorems.Lem_QSampVerif_HNSourceDilation
import Theorems.Lem_QSampVerif_HNPauliFMultiplication
import Theorems.Lem_QSampVerif_HNXYGeneratorProduct
import Theorems.Lem_QSampVerif_HNNativeSourceHiding

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def pauliAxisWord (W : Axis) (a : Qubits 9) : ExtendedPauli 9 :=
  ![xWord a, yWord a, zWord a, fWord a, gWord a] W

def rigidityGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  groupProductGateBudget B + conjugationGateBudget B + 16 * parityFactorBudget B + 6

theorem axisWord_multiplication_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (g : ExtendedPauli 9) (W : Axis) (a : Qubits 9) :
    let f := compiledPauliMatrix B j
    let w := pauliAxisWord W a
    sourceQuestionError S κ L first prep q (f g * f w - f (g * w)) ≤
      3000000000000 * sourceLocalLoss bits ε η + 750000000000 * η := by
  let δ := sourceLocalLoss bits ε η
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hGate : conjugationGateBudget B + 16 * parityFactorBudget B + 6 ≤ rigidityGateBudget B := by
    unfold rigidityGateBudget
    omega
  have hGroup : groupProductGateBudget B ≤ rigidityGateBudget B := by unfold rigidityGateBudget; omega
  have hLarge : largeParityGateBudget B ≤ rigidityGateBudget B := by
    unfold rigidityGateBudget conjugationGateBudget
    omega
  have hW : W = 0 ∨ W = 1 ∨ W = 2 ∨ W = 3 ∨ W = 4 := by revert W; decide
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · have h := compiledPauliMatrix_mul_xWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono hGroup) hComb wire hOut q hFit j g a
    change _ ≤ 1707237612032 * δ + 411569846432 * η at h
    exact h.trans (by change _ ≤ 3000000000000 * δ + 750000000000 * η; linarith only [hδ, hη])
  · have h := compiledPauliMatrix_mul_yWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono hGroup) hComb wire hOut q hFit j g a
    change _ ≤ 1707237612032 * δ + 411569846432 * η at h
    exact h.trans (by change _ ≤ 3000000000000 * δ + 750000000000 * η; linarith only [hδ, hη])
  · change sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j g * compiledPauliMatrix B j (zWord a) - compiledPauliMatrix B j (g * zWord a)) ≤
        3000000000000 * δ + 750000000000 * η
    rw [compiledPauliMatrix_mul_zWord, sub_self]
    have hZero : sourceQuestionError S κ L first prep q 0 = 0 := by simp [sourceQuestionError, bornWeight]
    rw [hZero]
    positivity
  · have h := compiledPauliMatrix_mul_fWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (rigidityGateBudget B) hGate hHide hComb wire hOut q hFit j g a
    dsimp only at h
    change _ ≤ 448 * (6624264832 * δ + 1599121264 * η) + 400 * (32 * δ + 12 * η) + 11204672 * δ + 1563864 * η at h
    exact h.trans (by change _ ≤ 3000000000000 * δ + 750000000000 * η; linarith only [hδ, hη])
  · have h := compiledPauliMatrix_mul_gWord_of_score S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono hLarge) wire hOut q hFit j g a
    change _ ≤ 42432 * δ + 5920 * η at h
    exact h.trans (by change _ ≤ 3000000000000 * δ + 750000000000 * η; linarith only [hδ, hη])

theorem axisWord_approximation_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (W : Axis) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q (compiledPauliMatrix B j (pauliAxisWord W a) - pauliBasisMatrix B W a) ≤
      5000000000 * sourceLocalLoss bits ε η + 1100000000 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hConj : conjugationGateBudget B ≤ rigidityGateBudget B := by unfold rigidityGateBudget; omega
  have hPhase : phaseTransferGateBudget B ≤ rigidityGateBudget B := by unfold rigidityGateBudget phaseTransferGateBudget; omega
  have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
  have hz : E 0 ≤ 5000000000 * δ + 1100000000 * η := by rw [hZero]; positivity
  have hW : W = 0 ∨ W = 1 ∨ W = 2 ∨ W = 3 ∨ W = 4 := by revert W; decide
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · change E (compiledPauliMatrix B j (xWord a) - pauliBasisMatrix B X a) ≤ _
    rw [compiledPauliMatrix_xWord, sub_self]
    exact hz
  · have h := compiledPauliMatrix_yWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono ((phaseGateBudget_le_transfer B).trans hPhase)) wire hOut q hFit j a
    change _ ≤ 169888 * δ + 23712 * η at h
    exact h.trans (by change _ ≤ 5000000000 * δ + 1100000000 * η; linarith only [hδ, hη])
  · change E (compiledPauliMatrix B j (zWord a) - pauliBasisMatrix B Z a) ≤ _
    rw [compiledPauliMatrix_zWord, sub_self]
    exact hz
  · have h := measuredFWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (rigidityGateBudget B) hConj hPhase hHide hComb wire hOut q hFit j a
    change _ ≤ 4413346816 * δ + 1065685768 * η at h
    exact h.trans (by change _ ≤ 5000000000 * δ + 1100000000 * η; linarith only [hδ, hη])
  · change E (compiledPauliMatrix B j (gWord a) - pauliBasisMatrix B G a) ≤ _
    rw [compiledPauliMatrix_gWord, sub_self]
    exact hz

/-- The measured parities of all five axes intertwine the signed native
dilation with the exact group action, uniformly on every first question. -/
theorem sourcePureParity_rigidity_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (W : Axis) (a : Qubits 9) :
    let V := sourceSignedDilation B j
    refMass (sourceQuestionDensity S κ L first prep q)
      (V *ₘ pauliBasisMatrix B W a - minusSectorAction (pauliAxisWord W a) *ₘ V) ≤
      6010000000000 * sourceLocalLoss bits ε η + 1502200000000 * η := by
  have h := sourceSignedDilation_measured_intertwining_le S κ L first B prep q j (pauliAxisWord W a) (pauliBasisMatrix B W a)
    (3000000000000 * sourceLocalLoss bits ε η + 750000000000 * η)
    (5000000000 * sourceLocalLoss bits ε η + 1100000000 * η)
    (fun g => axisWord_multiplication_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q hFit j g W a)
    (axisWord_approximation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q hFit j W a)
  dsimp only at h ⊢
  exact h.trans (le_of_eq (by ring))

end QSampVerif.HNTest
