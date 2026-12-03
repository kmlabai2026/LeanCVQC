import Theorems.Lem_QSampVerif_HNControlledCombination
import Theorems.Lem_QSampVerif_HNConjugationJointEffects

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem controlProjections_sum {I : Type*} [DecidableEq I] (Z : Matrix I I ℂ) :
    controlProjection Z false + controlProjection Z true = 1 := by
  simp only [controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul]
  module

theorem controlProjections_sub {I : Type*} [DecidableEq I] (Z : Matrix I I ℂ) :
    controlProjection Z false - controlProjection Z true = Z := by
  simp only [controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul]
  module

private theorem native_wrong_joint_effect {n : ℕ} (B : RoundStep n) (q : Str) (flag : Bool) (lab : Str) :
    nativeJointBitEffect B q (!reportBit lab) flag =
      1 - B.responseEffect q (conjugateConditionAgrees flag lab) := by
  rw [← B.responseEffect_compl]
  unfold nativeJointBitEffect
  congr 1
  funext raw
  unfold conjugateConditionAgrees
  change ((reportBit raw == !reportBit lab) && (raw.getD 1 false == flag)) = _
  cases flag <;> cases reportBit lab <;> cases reportBit raw <;> cases raw.getD 1 false <;> decide

/-- Protocol 4's two conditioned comparisons characterize the native
controlled observable, uniformly over the hidden first question. -/
theorem controlledComparison_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (p r : ParityLabel 9)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (hLoss : ∀ j flag wrap, conjugateTrialLoss S κ L first B prep decode p r j flag wrap ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (controlledCombinationGateCap B) η) :
    sourceQuestionError S κ L first prep q (controlledComparisonMatrix B p r) ≤ 1936 * ε + 528 * η := by
  let ℓ := Question.frameWidth 9
  let Q (j : Fin 4) := (conjugateCharacterization p r j false).first
  let qC := Q 2
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let init (f : Question 9) (rec : R) := compiledCHSHFirstState S κ L ℓ first (f.fixedCode ℓ)
    (runLayered prep (zeroState n)) rec
  let bit (f : Question 9) (rec : R) := reportBit (decodedLabel S κ L ℓ rec (f.fixedCode ℓ) decode)
  let U (flag : Bool) := smallAnswerMatrix B (Q (if flag then 1 else 0))
  let Z := smallAnswerMatrix B (Q 3)
  let C := smallAnswerMatrix B qC
  let P (flag : Bool) := controlProjection Z flag
  let joint (flag : Bool) := (conjugateCharacterization p r 2 flag).second.code
  let V (flag control : Bool) := B.responseSign (joint flag) (fun z => z.getD control.toNat false)
  let E := sourceQuestionError S κ L first prep qC
  have hPos : 0 < B.outW.length := by omega
  have hSmall (j : Fin 4) : (Q j).jointSize ≤ 3 := by change 0 ≤ 3; decide
  have hC : qC.jointSize ≤ 3 := hSmall 2
  have hChoice (flag : Bool) : (if flag then P true else P false) = P flag := by cases flag <;> rfl
  have hP : P false + P true = 1 := controlProjections_sum Z
  have hZ : P false - P true = Z := controlProjections_sub Z
  have hMarginal (flag control : Bool) : E ((if control then Z else U flag) - V flag control) ≤ 16 * ε + 4 * η := by
    have h := conjugateMarginal_error_of_hiding S κ L first B prep decode ε η p r flag control hOut qC hC
      (fun wrap => hLoss (conjugateMarginalSlot flag control) flag wrap) hHide
    cases flag <;> cases control <;> exact h
  have hRight (flag : Bool) : E ((U flag - V flag false) * Z) ≤ 64 * ε + 20 * η := by
    let m₀ : List (Fin B.outW.length) := [⟨0, hPos⟩]
    let u := smallAnswerWord B (Q (if flag then 1 else 0)) hPos
    let v := B.nativeParityReflection (joint flag) m₀
    let w := B.nativeParityReflection (Q 3).code m₀
    have hD (z : QState n) : runLayered u z - runLayered v z = (U flag - V flag false) *ᵥ z := by
      have hU : runLayered u z = U flag *ᵥ z := smallAnswerWord_run B (Q (if flag then 1 else 0)) hPos z
      have hV : runLayered v z = V flag false *ᵥ z := by
        change runLayered (B.nativeParityReflection (joint flag) m₀) z = _
        rw [B.nativeParityReflection_run]
        change B.responseSign (joint flag) (parityReport (([⟨0, hPos⟩] : List (Fin B.outW.length)).map Fin.val)) *ᵥ z = _
        rw [parityReport_head]
        rfl
      rw [hU, hV, Matrix.sub_mulVec]
    have hSize : numInstr u + numInstr v + 2 * numInstr w ≤ largeParityGateBudget B := by
      have hu := smallAnswerWord_numInstr_le B (Q (if flag then 1 else 0)) hPos
      have hv := B.nativeParityReflection_numInstr_le (joint flag) m₀
      have hw := B.nativeParityReflection_numInstr_le (Q 3).code m₀
      have hLen : m₀.length = 1 := rfl
      rw [hLen] at hv hw
      change numInstr u ≤ _ at hu
      change numInstr v ≤ _ at hv
      change numInstr w ≤ _ at hw
      unfold largeParityGateBudget magicSquareGateBudget
      omega
    have hMatch := (firstMarginal_reportBit_loss S κ L first B prep decode
      (conjugateCharacterization p r 3 false) rfl (hSmall 3)).trans (hLoss 3 false true)
    have hs := sourceQuestionError_native_switching S κ L first B prep u v (U flag - V flag false) hD qC (Q 3) hC
      (hSmall 3) (Q 3).code m₀ (largeParityGateBudget B) ε η (bit (Q 3))
      (by rw [parityReport_head]; exact hMatch) hSize hHide
    rw [parityReport_head] at hs
    change E ((U flag - V flag false) * Z) ≤ 2 * E (U flag - V flag false) + 32 * ε + 12 * η at hs
    have hm : E (U flag - V flag false) ≤ 16 * ε + 4 * η := hMarginal flag false
    linarith only [hs, hm]
  have hSigned (flag : Bool) :
      (∑ rec : R, bornWeight ((U flag * P flag) *ᵥ init qC rec - answerSign (bit qC rec) • (P flag *ᵥ init qC rec))) ≤
        240 * ε + 64 * η := by
    have hProjected := conjugation_right_projection_switch (U flag - V flag false) (P false) (P true) hP flag (init qC)
    rw [hChoice, hZ] at hProjected
    change E ((U flag - V flag false) * P flag) ≤ (E (U flag - V flag false) + E ((U flag - V flag false) * Z)) / 2 at hProjected
    have hm : E (U flag - V flag false) ≤ 16 * ε + 4 * η := hMarginal flag false
    have hProj : E ((U flag - V flag false) * P flag) ≤ 40 * ε + 12 * η := by
      linarith only [hProjected, hm, hRight flag]
    have hControl := native_conditioned_right_marginal_mass B (joint flag) (P false) (P true) hP flag (init qC)
    rw [hChoice, hZ] at hControl
    have hWrong : (∑ rec : R, bornWeight (nativeJointBitEffect B (joint flag) (!(bit qC rec)) flag *ᵥ init qC rec)) ≤ ε := by
      simp only [bit, native_wrong_joint_effect]
      exact (conjugateCondition_mismatch_le S κ L first B prep decode p r flag).trans (hLoss 2 flag false)
    have hBlock := native_conditioned_signed_block_transfer B (joint flag) (U flag) (P flag) flag (bit qC) (init qC)
    rw [hControl] at hBlock
    change _ ≤ 4 * (E ((U flag - V flag false) * P flag) + E (Z - V flag true) + _) at hBlock
    have hZMarg : E (Z - V flag true) ≤ 16 * ε + 4 * η := hMarginal flag true
    linarith only [hBlock, hProj, hZMarg, hWrong]
  have hWhole : (∑ rec : R, bornWeight (C *ᵥ init qC rec - answerSign (bit qC rec) • init qC rec)) ≤ 4 * ε := by
    have hEq (rec : R) := B.responseSign_bit_branch_defect qC.code (bit qC rec) reportBit (init qC rec)
    simp only [C, smallAnswerMatrix, hEq, ← Finset.mul_sum]
    have hm := (firstMarginal_reportBit_loss S κ L first B prep decode
      (conjugateCharacterization p r 2 false) rfl hC).trans (hLoss 2 false true)
    exact mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)
  have hCompare := conjugation_controlled_characterization C (U false) (U true) (P false) (P true) hP (bit qC) (init qC)
  change E (controlledComparisonMatrix B p r) ≤ _ at hCompare
  have hs := controlledComparison_hiding S κ L first B prep p r wire hPos (fun b => if b then qC else q)
    (by intro b; cases b <;> assumption) η hComb
  change |sourceQuestionError S κ L first prep q (controlledComparisonMatrix B p r) - E (controlledComparisonMatrix B p r)| ≤ _ at hs
  linarith [(abs_le.mp hs).2, hSigned false, hSigned true]

end QSampVerif.HNTest
