import Theorems.Lem_QSampVerif_HNControlZTrials
import Theorems.Lem_QSampVerif_HNSourceCombinationHiding

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def controlProjection {A : Type*} [DecidableEq A] (Zc : Matrix A A ℂ) (b : Bool) : Matrix A A ℂ :=
  (1 / 2 : ℂ) • (1 + answerSign b • Zc)

theorem controlProjection_responseEffect {n : ℕ} (B : RoundStep n) (q : Question 9) (b : Bool) :
    controlProjection (smallAnswerMatrix B q) b =
      B.responseEffect q.code (fun s => decide (reportBit s = b)) := by
  have hTwo (M : Matrix (Qubits n) (Qubits n) ℂ) : (2 : ℝ) • M = (2 : ℂ) • M := by
    ext x y
    simp [Complex.real_smul, smul_eq_mul]
  have hTrue : (fun s => decide (reportBit s = true)) = reportBit := by
    funext s
    cases reportBit s <;> rfl
  have hFalse : (fun s => decide (reportBit s = false)) = fun s => !reportBit s := by
    funext s
    cases reportBit s <;> rfl
  cases b
  · simp only [controlProjection, smallAnswerMatrix, answerSign, Bool.false_eq_true, if_false, one_smul,
      RoundStep.responseSign, hFalse, B.responseEffect_compl]
    rw [hTwo]
    module
  · simp only [controlProjection, smallAnswerMatrix, answerSign, if_true, neg_one_smul,
      RoundStep.responseSign, hTrue]
    rw [hTwo]
    module

noncomputable def controlledComparisonMatrix {n : ℕ} (B : RoundStep n) (p r : ParityLabel 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let A := smallAnswerMatrix B (.small (.small (.parity p)))
  let D := smallAnswerMatrix B (.small (.small (.parity r)))
  let C := smallAnswerMatrix B (.small (.small (.conjugate p r)))
  let Zc := smallAnswerMatrix B (.small (.small .auxiliaryZ))
  C - (A * controlProjection Zc false + D * controlProjection Zc true)

private def controlledCombinationWords {n : ℕ} (B : RoundStep n) (p r : ParityLabel 9)
    (wire : Fin n) (h : 0 < B.outW.length) : Fin 8 → Layered n :=
  let A := smallAnswerWord B (.small (.small (.parity p))) h
  let D := smallAnswerWord B (.small (.small (.parity r))) h
  let C := smallAnswerWord B (.small (.small (.conjugate p r))) h
  let Z := smallAnswerWord B (.small (.small .auxiliaryZ)) h
  let m := nativeNegation wire
  ![C, C, A ++ m, (Z ++ A) ++ m, D ++ m, Z ++ D, [], m]

def controlledCombinationGateCap {n : ℕ} (B : RoundStep n) : ℕ :=
  2 * (8 * (n + numInstr B.circ) + 2) + 6

theorem controlledCombinationWords_size_le {n : ℕ} (B : RoundStep n) (p r : ParityLabel 9)
    (wire : Fin n) (h : 0 < B.outW.length) (j : Fin 8) :
    numInstr (controlledCombinationWords B p r wire h j) ≤ controlledCombinationGateCap B := by
  have ha := smallAnswerWord_numInstr_le B (.small (.small (.parity p))) h
  have hb := smallAnswerWord_numInstr_le B (.small (.small (.parity r))) h
  have hc := smallAnswerWord_numInstr_le B (.small (.small (.conjugate p r))) h
  have hz := smallAnswerWord_numInstr_le B (.small (.small .auxiliaryZ)) h
  have hn : numInstr (nativeNegation wire) = 6 := rfl
  have hAdd (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hi : numInstr ([] : Layered n) = 0 := rfl
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change numInstr (smallAnswerWord B (.small (.small (.conjugate p r))) h) ≤ _
    unfold controlledCombinationGateCap
    omega
  · change numInstr (smallAnswerWord B (.small (.small (.conjugate p r))) h) ≤ _
    unfold controlledCombinationGateCap
    omega
  · change numInstr (smallAnswerWord B (.small (.small (.parity p))) h ++ nativeNegation wire) ≤ _
    rw [hAdd, hn]
    unfold controlledCombinationGateCap
    omega
  · change numInstr ((smallAnswerWord B (.small (.small .auxiliaryZ)) h ++
      smallAnswerWord B (.small (.small (.parity p))) h) ++ nativeNegation wire) ≤ _
    rw [hAdd, hAdd, hn]
    unfold controlledCombinationGateCap
    omega
  · change numInstr (smallAnswerWord B (.small (.small (.parity r))) h ++ nativeNegation wire) ≤ _
    rw [hAdd, hn]
    unfold controlledCombinationGateCap
    omega
  · change numInstr (smallAnswerWord B (.small (.small .auxiliaryZ)) h ++
      smallAnswerWord B (.small (.small (.parity r))) h) ≤ _
    rw [hAdd]
    unfold controlledCombinationGateCap
    omega
  · change numInstr ([] : Layered n) ≤ _
    rw [hi]
    exact Nat.zero_le _
  · change numInstr (nativeNegation wire) ≤ _
    rw [hn]
    unfold controlledCombinationGateCap
    omega

theorem controlledCombinationWords_run {n : ℕ} (B : RoundStep n) (p r : ParityLabel 9)
    (wire : Fin n) (h : 0 < B.outW.length) (ψ : QState n) :
    (∑ j, runLayered (controlledCombinationWords B p r wire h j) ψ) =
      ((2 : ℂ) • controlledComparisonMatrix B p r) *ᵥ ψ := by
  let A := smallAnswerMatrix B (.small (.small (.parity p)))
  let D := smallAnswerMatrix B (.small (.small (.parity r)))
  let C := smallAnswerMatrix B (.small (.small (.conjugate p r)))
  let Z := smallAnswerMatrix B (.small (.small .auxiliaryZ))
  have hAppend (u v : Layered n) (z : QState n) : runLayered (u ++ v) z = runLayered v (runLayered u z) :=
    List.foldl_append
  have hMatrix :
      (2 : ℂ) • controlledComparisonMatrix B p r = C + C - A - A * Z - D + D * Z := by
    change (2 : ℂ) • (C - (A * controlProjection Z false + D * controlProjection Z true)) = _
    simp only [controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg]
    module
  rw [hMatrix]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, controlledCombinationWords, Matrix.cons_val_zero, Matrix.cons_val_succ,
    hAppend, smallAnswerWord_run, nativeNegation_run, Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec]
  change C *ᵥ ψ + (C *ᵥ ψ + (-(A *ᵥ ψ) + (-((A * Z) *ᵥ ψ) +
    (-(D *ᵥ ψ) + ((D * Z) *ᵥ ψ + (ψ + (-ψ + 0))))))) = _
  abel

private theorem sourceQuestionError_two_smul {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (D : Matrix (Qubits n) (Qubits n) ℂ) :
    sourceQuestionError S κ L first prep q ((2 : ℂ) • D) = 4 * sourceQuestionError S κ L first prep q D := by
  have h (v : QState n) : bornWeight ((2 : ℂ) • v) = 4 * bornWeight v := by
    have hReal : Complex.ofReal (Real.sqrt 4) = 2 := by norm_num
    rw [← hReal, bornWeight_scaleSqrt 4 (by norm_num)]
  simp only [sourceQuestionError, Matrix.smul_mulVec, h, Finset.mul_sum]

/-- The exact eight-word experiment hides the controlled-observable defect
between any two framed source questions. -/
theorem controlledComparison_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (p r : ParityLabel 9) (wire : Fin n) (hOut : 0 < B.outW.length)
    (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3) (η : ℝ)
    (hHide : SourceCombinationHiding S κ L first prep 3 (controlledCombinationGateCap B) η) :
    |sourceQuestionError S κ L first prep (q false) (controlledComparisonMatrix B p r) -
      sourceQuestionError S κ L first prep (q true) (controlledComparisonMatrix B p r)| ≤ 16 * η := by
  let words := controlledCombinationWords B p r wire hOut ∘ bitsEquivFin 3
  have hRun (ψ : QState n) : (∑ j, runLayered (words j) ψ) =
      ((2 : ℂ) • controlledComparisonMatrix B p r) *ᵥ ψ :=
    ((bitsEquivFin 3).sum_comp (fun j => runLayered (controlledCombinationWords B p r wire hOut j) ψ)).trans
      (controlledCombinationWords_run B p r wire hOut ψ)
  have h := sourceError_combination_hiding S κ L first prep words (controlledCombinationGateCap B) _ hRun
    q hFit η (fun j => controlledCombinationWords_size_le B p r wire hOut (bitsEquivFin 3 j)) hHide
  rw [sourceQuestionError_two_smul, sourceQuestionError_two_smul, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
  norm_num at h
  linarith

end QSampVerif.HNTest
