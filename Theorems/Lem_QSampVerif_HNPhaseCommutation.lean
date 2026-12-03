import Theorems.Lem_QSampVerif_HNPhaseTransfer

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private def phaseCommuteSign (a b : Qubits 9) (position pos : Fin 3) : Bool :=
  if position = pos then false else dotBits b a

/-- Move a full-report observable through its own three-axis phase. The
matching axis commutes exactly and the two other signs cancel. -/
theorem phaseTriple_commutation_expansion {n : ℕ} (B : RoundStep n) (group : Bool)
    (a b : Qubits 9) (pos : Fin 3) :
    let U := fun i => pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group i)) a
    let W := pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group pos)) b
    let p := phaseCommuteSign a b
    let D := fun i => W * U i - answerSign (p i pos) • (U i * W)
    W * phaseTripleMatrix B group a - phaseTripleMatrix B group a * W =
      D 0 * U 1 * U 2 + answerSign (p 0 pos) • (U 0 * (D 1 * U 2)) +
        answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2)) := by
  let U := fun i => pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group i)) a
  let W := pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group pos)) b
  let p := phaseCommuteSign a b
  let D := fun i => W * U i - answerSign (p i pos) • (U i * W)
  have hSign : (answerSign (p 0 pos) * answerSign (p 1 pos)) * answerSign (p 2 pos) = 1 := by
    fin_cases pos <;> cases h : dotBits b a <;> simp [p, phaseCommuteSign, answerSign, h]
  change W * (U 0 * U 1 * U 2) - U 0 * U 1 * U 2 * W =
    D 0 * U 1 * U 2 + answerSign (p 0 pos) • (U 0 * (D 1 * U 2)) +
      answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2))
  simp only [D, answerSign_xor, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_smul, Matrix.mul_assoc, hSign, one_smul]
  abel

/-- Each physical phase centralizes every parity from its own source
triple with two explicit right insertions of tested native reflection words. -/
theorem phaseTriple_commutation_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (a b : Qubits 9) (pos : Fin 3) :
    let W := pauliBasisMatrix B (sourceAxes group (phaseAxisIndex group pos)) b
    sourceQuestionError S κ L first prep q
      (W * phaseTripleMatrix B group a - phaseTripleMatrix B group a * W) ≤
      1188608 * sourceLocalLoss bits ε η + 165952 * η := by
  let idx := phaseAxisIndex group
  let axis := fun i => sourceAxes group (idx i)
  let U := fun i => pauliBasisMatrix B (axis i) a
  let W := pauliBasisMatrix B (axis pos) b
  let p := phaseCommuteSign a b
  let D := fun i => W * U i - answerSign (p i pos) • (U i * W)
  let δ := sourceLocalLoss bits ε η
  let E := sourceQuestionError S κ L first prep q
  let C := 42432 * δ + 5920 * η
  have hLocal (i : Fin 3) : E (D i) ≤ C := by
    by_cases h : i = pos
    · subst i
      have hComm : W * U pos = U pos * W := by
        dsimp only [W, U]
        rw [pauliBasisMatrix_xor, pauliBasisMatrix_xor]
        exact congrArg (pauliBasisMatrix B (axis pos)) (funext fun j => Bool.xor_comm _ _)
      have hZero : D pos = 0 := by simp [D, p, phaseCommuteSign, answerSign, hComm]
      rw [hZero]
      have hEZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
      rw [hEZero]
      have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
      positivity
    · have hne : idx i ≠ idx pos := fun he => h (phaseAxisIndex_injective group he)
      have hs : p i pos = dotBits b a := if_neg h
      simpa only [D, hs, W, U, axis, E, C, δ] using
        largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
          (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit group
          (idx pos) (idx i) hne b a
  have hInsert (i j k : Fin 3) :
      E (D i * U j) ≤ 2 * E (D i) + 32 * δ + 12 * η ∧
        E (D i * U j * U k) ≤ 4 * E (D i) + 96 * δ + 36 * η := by
    have h := largeParity_products_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (phaseTransferGateBudget B) hHide wire hOut q hFit [(axis pos, b), (axis i, a)] [(axis i, a), (axis pos, b)]
      (p i pos) group group (idx j) (idx k) a a (by
        change 8 * parityFactorBudget B + 6 ≤ 10 * parityFactorBudget B + 6
        omega)
    simpa only [largeParityProduct, Matrix.mul_one, D, W, U, axis, E, δ] using h
  let e₀ := D 0 * U 1 * U 2
  let e₁ := answerSign (p 0 pos) • (U 0 * (D 1 * U 2))
  let e₂ := answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2))
  have h₀ : E e₀ ≤ 4 * C + 96 * δ + 36 * η := by
    have h := (hInsert 0 1 2).2
    linarith [hLocal 0]
  have iso (i : Fin 3) : (U i)ᴴ * U i = 1 := pauliBasisMatrix_isometry _ _ _
  have h₁ : E e₁ ≤ 2 * C + 32 * δ + 12 * η := by
    change E (answerSign (p 0 pos) • (U 0 * (D 1 * U 2))) ≤ _
    rw [show E (answerSign (p 0 pos) • (U 0 * (D 1 * U 2))) = E (U 0 * (D 1 * U 2)) from
      sourceQuestionError_sign S κ L first prep q _ _, show E (U 0 * (D 1 * U 2)) = E (D 1 * U 2) from
      sourceQuestionError_left_iso S κ L first prep q _ _ (iso 0)]
    linarith [(hInsert 1 2 2).1, hLocal 1]
  have h₂ : E e₂ ≤ C := by
    change E (answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2))) ≤ _
    rw [show E (answerSign (xor (p 0 pos) (p 1 pos)) • (U 0 * (U 1 * D 2))) = E (U 0 * (U 1 * D 2)) from
      sourceQuestionError_sign S κ L first prep q _ _, show E (U 0 * (U 1 * D 2)) = E (U 1 * D 2) from
      sourceQuestionError_left_iso S κ L first prep q _ _ (iso 0), show E (U 1 * D 2) = E (D 2) from
      sourceQuestionError_left_iso S κ L first prep q _ _ (iso 1)]
    exact hLocal 2
  have hSum : E (e₀ + e₁ + e₂) ≤ 4 * (E e₀ + E e₁ + E e₂) :=
    sourceQuestionError_add_three_le S κ L first prep q _ _ _
  change E (W * phaseTripleMatrix B group a - phaseTripleMatrix B group a * W) ≤ 1188608 * δ + 165952 * η
  rw [phaseTriple_commutation_expansion B group a b pos]
  change E (e₀ + e₁ + e₂) ≤ _
  dsimp only [C] at h₀ h₁ h₂
  linarith

/-- The original phase centralizes the other source triple after transferring
to its matching alternate phase and switching back in the right-shifted term. -/
theorem phaseMask_commutation_other_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (a b : Qubits 9) (pos : Fin 3) :
    let E := sourceQuestionError S κ L first prep q
    let W := pauliBasisMatrix B (sourceAxes true (phaseAxisIndex true pos)) b
    let D := pauliBasisMatrix B Y a * pauliBasisMatrix B X a - pauliBasisMatrix B F a * pauliBasisMatrix B G a
    E (W * phaseMaskMatrix B a - phaseMaskMatrix B a * W) ≤
      96 * E D + 8829568 * sourceLocalLoss bits ε η + 1232752 * η := by
  let E := sourceQuestionError S κ L first prep q
  let W := pauliBasisMatrix B (sourceAxes true (phaseAxisIndex true pos)) b
  let D := pauliBasisMatrix B Y a * pauliBasisMatrix B X a - pauliBasisMatrix B F a * pauliBasisMatrix B G a
  let δ := sourceLocalLoss bits ε η
  let Δ := phaseMaskMatrix B a
  let Δ' := alternatePhaseMaskMatrix B a
  let T := Δ - Δ'
  let M := W * Δ' - Δ' * W
  have hEq : W * Δ - Δ * W = W * T + M + -(T * W) := by
    simp only [T, M, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hT : E T ≤ 8 * E D + 339584 * δ + 47408 * η :=
    phaseTransfer_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore hHide wire hOut q hFit a
  have hM : E M ≤ 1188608 * δ + 165952 * η :=
    phaseTriple_commutation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide
      wire hOut q hFit true a b pos
  have hI : E (T * W) ≤ 2 * E T + 32 * δ + 12 * η :=
    (phaseTransfer_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide
      wire hOut q hFit a b b true true (phaseAxisIndex true pos) (phaseAxisIndex true pos)).1
  have hSum := sourceQuestionError_add_three_le S κ L first prep q (W * T) M (-(T * W))
  dsimp only at hSum
  have hNeg : sourceQuestionError S κ L first prep q (-(T * W)) =
      sourceQuestionError S κ L first prep q (T * W) := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q (T * W) true
  rw [sourceQuestionError_left_iso S κ L first prep q W T (pauliBasisMatrix_isometry _ _ _), hNeg] at hSum
  change E (W * Δ - Δ * W) ≤ 96 * E D + 8829568 * δ + 1232752 * η
  rw [hEq]
  change E (W * T + M + -(T * W)) ≤ 4 * (E T + E M + E (T * W)) at hSum
  linarith

end QSampVerif.HNTest
