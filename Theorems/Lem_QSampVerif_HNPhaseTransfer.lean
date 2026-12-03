import Theorems.Lem_QSampVerif_HNLargeParityProducts
import Theorems.Lem_QSampVerif_HNPhaseSoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def phaseTransferGateBudget {n : ℕ} (B : RoundStep n) : ℕ := 10 * parityFactorBudget B + 6

theorem phaseGateBudget_le_transfer {n : ℕ} (B : RoundStep n) :
    phaseGateBudget B ≤ phaseTransferGateBudget B := by
  unfold phaseGateBudget phaseTransferGateBudget parityFactorBudget
  omega

theorem largeParityGateBudget_le_transfer {n : ℕ} (B : RoundStep n) (hOut : 9 ≤ B.outW.length) :
    largeParityGateBudget B ≤ phaseTransferGateBudget B := by
  unfold largeParityGateBudget magicSquareGateBudget phaseTransferGateBudget parityFactorBudget
  omega

/-- The three axes in the order of Δ or its alternate form. The returned
indices refer to the original source triple. -/
def phaseAxisIndex (group : Bool) : Fin 3 → Fin 3 :=
  if group then ![1, 0, 2] else ![1, 2, 0]

theorem phaseAxisIndex_injective (group : Bool) : Function.Injective (phaseAxisIndex group) := by
  intro i j h
  cases group <;> fin_cases i <;> fin_cases j <;> first | rfl | contradiction

noncomputable def phaseTripleMatrix {n : ℕ} (B : RoundStep n) (group : Bool) (a : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let W := fun j => pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group j)) a
  W 0 * W 1 * W 2

noncomputable abbrev phaseMaskMatrix {n : ℕ} (B : RoundStep n) (a : Qubits 9) :=
  phaseTripleMatrix B false a

noncomputable abbrev alternatePhaseMaskMatrix {n : ℕ} (B : RoundStep n) (a : Qubits 9) :=
  phaseTripleMatrix B true a

theorem phaseMaskMatrix_coordinate {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    phaseMaskMatrix B (coordinateMask j) = pauliPhaseOperator B j := rfl

/-- Isolate the one mixed YX/FG comparison in the transfer from Δ to its
alternate form, with the other two terms signed commutation defects. -/
theorem phaseTransfer_expansion {n : ℕ} (B : RoundStep n) (a : Qubits 9) :
    let y := pauliBasisMatrix B Y a
    let z := pauliBasisMatrix B Z a
    let x := pauliBasisMatrix B X a
    let f := pauliBasisMatrix B F a
    let g := pauliBasisMatrix B G a
    let s := answerSign (dotBits a a)
    phaseMaskMatrix B a - alternatePhaseMaskMatrix B a =
      y * (z * x - s • (x * z)) + s • ((y * x - f * g) * z) +
        s • (f * (g * z - s • (z * g))) := by
  dsimp only
  change pauliBasisMatrix B Y a * pauliBasisMatrix B Z a * pauliBasisMatrix B X a -
    pauliBasisMatrix B F a * pauliBasisMatrix B Z a * pauliBasisMatrix B G a = _
  have h : answerSign (dotBits a a) * answerSign (dotBits a a) = 1 := by
    cases dotBits a a <;> simp [answerSign]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, smul_sub, smul_smul,
    Matrix.mul_assoc, h, one_smul]
  abel

/-- Lemma 4.16's transfer between the two physical realizations of the phase,
conditional on the one mixed-basis comparison from Proposition 4.15. -/
theorem phaseTransfer_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (a : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    let D := pauliBasisMatrix B Y a * pauliBasisMatrix B X a - pauliBasisMatrix B F a * pauliBasisMatrix B G a
    E (phaseMaskMatrix B a - alternatePhaseMaskMatrix B a) ≤ 8 * E D + 339584 * δ + 47408 * η := by
  let x := pauliBasisMatrix B X a
  let y := pauliBasisMatrix B Y a
  let z := pauliBasisMatrix B Z a
  let f := pauliBasisMatrix B F a
  let g := pauliBasisMatrix B G a
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let s := answerSign (dotBits a a)
  let U := z * x - s • (x * z)
  let V := g * z - s • (z * g)
  let D := y * x - f * g
  have hU : E U ≤ 42432 * δ + 5920 * η :=
    largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit false 2 0 (by decide) a a
  have hV : E V ≤ 42432 * δ + 5920 * η :=
    largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit true 2 0 (by decide) a a
  have hD : E (D * z) ≤ 2 * E D + 32 * δ + 12 * η := by
    have h := largeParity_products_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (phaseTransferGateBudget B) hHide wire hOut q hFit [(Y, a), (X, a)] [(F, a), (G, a)] false
      false false 2 2 a a (by unfold phaseTransferGateBudget; simp only [List.length_cons, List.length_nil]; omega)
    dsimp only at h
    simpa only [largeParityProduct, Matrix.mul_one, answerSign, Bool.false_eq_true, if_false, one_smul, z, D,
      show sourceAxes false 2 = Z from rfl, x, y, f, g, E, δ] using h.1
  have hSum := sourceQuestionError_add_three_le S κ L first prep q (y * U) (s • (D * z)) (s • (f * V))
  dsimp only [s] at hSum
  rw [sourceQuestionError_sign, sourceQuestionError_sign,
    sourceQuestionError_left_iso S κ L first prep q y U (pauliBasisMatrix_isometry B Y a),
    sourceQuestionError_left_iso S κ L first prep q f V (pauliBasisMatrix_isometry B F a)] at hSum
  change E (phaseMaskMatrix B a - alternatePhaseMaskMatrix B a) ≤ _
  rw [phaseTransfer_expansion]
  change E (y * U + s • (D * z) + s • (f * V)) ≤ _
  change E (y * U + s • (D * z) + s • (f * V)) ≤ 4 * (E U + E (D * z) + E V) at hSum
  linarith

/-- One or two native right insertions of the actual phase-transfer defect. -/
theorem phaseTransfer_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (a b c : Qubits 9) (group₁ group₂ : Bool) (i₁ i₂ : Fin 3) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    let D := phaseMaskMatrix B a - alternatePhaseMaskMatrix B a
    let U := pauliBasisMatrix B (sourceAxes group₁ i₁) b
    let V := pauliBasisMatrix B (sourceAxes group₂ i₂) c
    E (D * U) ≤ 2 * E D + 32 * δ + 12 * η ∧
      E (D * U * V) ≤ 4 * E D + 96 * δ + 36 * η := by
  have h := largeParity_products_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
    (phaseTransferGateBudget B) hHide wire hOut q hFit [(Y, a), (Z, a), (X, a)] [(F, a), (Z, a), (G, a)] false
    group₁ group₂ i₁ i₂ b c (by exact le_rfl)
  simpa only [largeParityProduct, Matrix.mul_one, answerSign, Bool.false_eq_true, if_false, one_smul,
    show phaseMaskMatrix B a = pauliBasisMatrix B Y a * pauliBasisMatrix B Z a * pauliBasisMatrix B X a from rfl,
    show alternatePhaseMaskMatrix B a = pauliBasisMatrix B F a * pauliBasisMatrix B Z a * pauliBasisMatrix B G a from rfl,
    Matrix.mul_assoc] using h

end QSampVerif.HNTest
