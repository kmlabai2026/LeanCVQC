import Theorems.Lem_QSampVerif_HNParitySuffix
import Theorems.Lem_QSampVerif_HNPhaseSoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def anchorFactors (j : Fin 9) : List ParityFactor :=
  [(Y, coordinateMask j), (Z, coordinateMask j), (X, coordinateMask j)]

theorem product_anchorFactors {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    largeParityProduct B (anchorFactors j) = pauliPhaseOperator B j := by
  simp [anchorFactors, largeParityProduct, pauliPhaseOperator, Matrix.mul_assoc]

theorem largeParityProduct_append {n : ℕ} (B : RoundStep n) (u v : List ParityFactor) :
    largeParityProduct B (u ++ v) = largeParityProduct B u * largeParityProduct B v := by
  induction u with
  | nil => simp [largeParityProduct]
  | cons p u ih =>
    rcases p with ⟨W, a⟩
    simp [largeParityProduct, ih, Matrix.mul_assoc]

private theorem phasePower_carry_bits (u v : ZMod 4) :
    (u + v).val.testBit 0 = xor (u.val.testBit 0) (v.val.testBit 0) ∧
    (u + v).val.testBit 1 = xor (xor (u.val.testBit 1) (v.val.testBit 1))
      (u.val.testBit 0 && v.val.testBit 0) := by decide +revert

/-- Multiplying the declared phase powers differs from the declared sum only
when the low exponent bits produce a carry. -/
theorem pauliPhasePower_mul_expansion {n : ℕ} (B : RoundStep n) (j : Fin 9) (u v : ZMod 4) :
    let D := pauliPhaseOperator B j
    pauliPhasePower B j u * pauliPhasePower B j v - pauliPhasePower B j (u + v) =
      if u.val.testBit 0 && v.val.testBit 0 then
        answerSign (xor (u.val.testBit 1) (v.val.testBit 1)) • (D * D + 1) else 0 := by
  obtain ⟨hLow, hHigh⟩ := phasePower_carry_bits u v
  simp only [pauliPhasePower, hLow, hHigh, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  cases u.val.testBit 0 <;> cases v.val.testBit 0 <;>
    cases u.val.testBit 1 <;> cases v.val.testBit 1 <;>
      simp [answerSign, smul_add, sub_eq_add_neg]

/-- The phase-power carry estimate survives an arbitrary finite suffix of
tested native parities. Its only elementary defect is the checked phase square. -/
theorem pauliPhasePower_mul_suffix_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (u v : ZMod 4) (xs : List TestedParity)
    (hSize : (6 + 2 * xs.length) * parityFactorBudget B + 6 ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    let k : ℝ := (2 : ℝ)^xs.length
    let δ := sourceLocalLoss bits ε η
    E ((pauliPhasePower B j u * pauliPhasePower B j v - pauliPhasePower B j (u + v)) *
      largeParityProduct B (xs.map TestedParity.factor)) ≤
        k * (679040 * δ + 94768 * η) + (k - 1) * (32 * δ + 12 * η) := by
  let E := sourceQuestionError S κ L first prep q
  let a := pauliPhaseOperator B j
  let X := largeParityProduct B (xs.map TestedParity.factor)
  let δ := sourceLocalLoss bits ε η
  let k : ℝ := (2 : ℝ)^xs.length
  have hk : 0 ≤ k := by dsimp [k]; positivity
  change E ((pauliPhasePower B j u * pauliPhasePower B j v - pauliPhasePower B j (u + v)) * X) ≤ _
  rw [pauliPhasePower_mul_expansion]
  split
  · simp only [Matrix.smul_mul]
    rw [show E (answerSign (xor (u.val.testBit 1) (v.val.testBit 1)) • ((a * a + 1) * X)) =
      E ((a * a + 1) * X) from sourceQuestionError_sign S κ L first prep q _ _]
    have hBudget : phaseGateBudget B ≤ gates := by
      change 6 * parityFactorBudget B + 6 ≤ gates
      simp only [Nat.add_mul] at hSize
      omega
    have hSq : E (a * a + 1) ≤ 679040 * δ + 94768 * η :=
      pauliPhase_square_of_score S κ L bits first B prep decode ε η hη hChsh hScore
        (hHide.mono hBudget) wire hOut q hFit j
    have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
      gates hHide wire hOut q hFit (anchorFactors j ++ anchorFactors j) [] true xs hSize
    have hSw : E ((a * a + 1) * X) ≤ k * E (a * a + 1) + (k - 1) * (32 * δ + 12 * η) := by
      simpa only [largeParityProduct_append, product_anchorFactors, largeParityProduct, answerSign, if_true,
        neg_one_smul, sub_neg_eq_add, a, X, E, k, δ] using h
    exact hSw.trans (add_le_add (mul_le_mul_of_nonneg_left hSq hk) le_rfl)
  · rw [Matrix.zero_mul]
    have hEZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    rw [hEZero]
    have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
    have hk₁ : 1 ≤ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hk' : 0 ≤ k - 1 := sub_nonneg.mpr hk₁
    change 0 ≤ k * (679040 * δ + 94768 * η) + (k - 1) * (32 * δ + 12 * η)
    positivity

end QSampVerif.HNTest
