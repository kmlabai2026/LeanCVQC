import Theorems.Lem_QSampVerif_HNConjugationWords

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private def projectedConjugationTerms : Option Bool → Fin 8 → (Bool × List ConjugationObservable)
  | none => ![(false, [.r, .b]), (true, [.a, .r]),
      (false, [.controlZ, .r, .b]), (true, [.controlZ, .a, .r]),
      (false, [.r, .a]), (true, [.b, .r]),
      (true, [.controlZ, .r, .a]), (false, [.controlZ, .b, .r])]
  | some false => ![(false, [.a, .r]), (true, [.r, .b]),
      (false, [.controlZ, .a, .r]), (true, [.controlZ, .r, .b]),
      (false, []), (true, []), (false, []), (true, [])]
  | some true => ![(false, [.r, .a]), (true, [.b, .r]),
      (true, [.controlZ, .r, .a]), (false, [.controlZ, .b, .r]),
      (false, []), (true, []), (false, []), (true, [])]

noncomputable def projectedConjugationMatrix {n : ℕ} (B : RoundStep n) (p : ConjugationLabels)
    (block : Option Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  let A := smallAnswerMatrix B (ConjugationObservable.a.question p)
  let D := smallAnswerMatrix B (ConjugationObservable.b.question p)
  let R := smallAnswerMatrix B (ConjugationObservable.r.question p)
  let Z := smallAnswerMatrix B (ConjugationObservable.controlZ.question p)
  match block with
  | none => controlProjection Z false * (R * D - A * R) + controlProjection Z true * (R * A - D * R)
  | some false => controlProjection Z false * (A * R - R * D)
  | some true => controlProjection Z true * (R * A - D * R)

private theorem projectedConjugationTerms_length (block : Option Bool) (j : Fin 8) :
    (projectedConjugationTerms block j).2.length ≤ 3 := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  cases block with
  | none => rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | some f => cases f <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem projectedConjugationTerms_sum {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) (block : Option Bool) :
    (∑ j : Fin 8, answerSign (projectedConjugationTerms block j).1 •
      conjugationWordMatrix B p (projectedConjugationTerms block j).2) =
      (2 : ℂ) • projectedConjugationMatrix B p block := by
  cases block with
  | none =>
    simp only [projectedConjugationTerms, projectedConjugationMatrix, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, conjugationWordMatrix, mul_one, add_zero,
      controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
      Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.neg_mul, ← Matrix.mul_assoc]
    module
  | some flag =>
    cases flag <;>
      simp only [projectedConjugationTerms, projectedConjugationMatrix, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, conjugationWordMatrix, mul_one, add_zero,
        controlProjection, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
        Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.neg_mul, ← Matrix.mul_assoc] <;>
      module

private def nativeProjectedConjugationWord {n : ℕ} (B : RoundStep n) (p : ConjugationLabels)
    (h : 0 < B.outW.length) (wire : Fin n) (block : Option Bool) (j : Qubits 3) : Layered n :=
  let t := projectedConjugationTerms block (bitsEquivFin 3 j)
  nativeConjugationWord B p h t.2 ++ (if t.1 then nativeNegation wire else [])

private theorem nativeProjectedConjugationWord_size_le {n : ℕ} (B : RoundStep n) (p : ConjugationLabels)
    (h : 0 < B.outW.length) (wire : Fin n) (block : Option Bool) (j : Qubits 3) :
    numInstr (nativeProjectedConjugationWord B p h wire block j) ≤ 3 * (8 * (n + numInstr B.circ) + 2) + 6 := by
  let t := projectedConjugationTerms block (bitsEquivFin 3 j)
  have hSize := nativeConjugationWord_size_le B p h t.2
  have hLength : t.2.length ≤ 3 := projectedConjugationTerms_length block (bitsEquivFin 3 j)
  have hSuffix : numInstr (if t.1 then nativeNegation wire else []) ≤ 6 := by
    split
    · change 6 ≤ 6
      decide
    · change 0 ≤ 6
      decide
  have hAppend (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  change numInstr (nativeConjugationWord B p h t.2 ++ (if t.1 then nativeNegation wire else [])) ≤ _
  rw [hAppend]
  exact Nat.add_le_add (hSize.trans (Nat.mul_le_mul_right _ hLength)) hSuffix

private theorem nativeProjectedConjugationWord_sum_run {n : ℕ} (B : RoundStep n) (p : ConjugationLabels)
    (h : 0 < B.outW.length) (wire : Fin n) (block : Option Bool) (z : QState n) :
    (∑ j, runLayered (nativeProjectedConjugationWord B p h wire block j) z) =
      ((2 : ℂ) • projectedConjugationMatrix B p block) *ᵥ z := by
  have hAppend (a b : Layered n) (v : QState n) : runLayered (a ++ b) v = runLayered b (runLayered a v) :=
    List.foldl_append
  have hSuffix (f : Bool) (v : QState n) : runLayered (if f then nativeNegation wire else []) v = answerSign f • v := by
    cases f <;> simp [answerSign, nativeNegation_run] <;> rfl
  simp only [nativeProjectedConjugationWord, hAppend, hSuffix, nativeConjugationWord_run, ← Matrix.smul_mulVec]
  calc
    _ = ∑ i : Fin 8, (answerSign (projectedConjugationTerms block i).1 •
        conjugationWordMatrix B p (projectedConjugationTerms block i).2) *ᵥ z :=
      (bitsEquivFin 3).sum_comp (fun i => (answerSign (projectedConjugationTerms block i).1 •
        conjugationWordMatrix B p (projectedConjugationTerms block i).2) *ᵥ z)
    _ = _ := by rw [← Matrix.sum_mulVec, projectedConjugationTerms_sum]

/-- The same native eight-term combination switches the controlled error
or either of its signed blocks on the exact compiled first-round family. -/
theorem projectedConjugation_switch_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (block : Option Bool) (o : ConjugationObservable) :
    let p := sourceConjugationLabels relation a b
    let D := projectedConjugationMatrix B p block
    let U := smallAnswerMatrix B (o.question p)
    let E := sourceQuestionError S κ L first prep q
    let loss := 128 * sourceLocalLoss bits ε η + 48 * η
    E (D * U) ≤ 2 * E D + loss ∧ E D ≤ 2 * E (D * U) + loss := by
  let p := sourceConjugationLabels relation a b
  let U := smallAnswerMatrix B (o.question p)
  let D := projectedConjugationMatrix B p block
  let w := nativeProjectedConjugationWord B p hOut wire block
  let E := sourceQuestionError S κ L first prep q
  have hCap (j : Qubits 3) : numInstr (smallAnswerWord B (o.question p) hOut) + numInstr (w j) ≤ conjugationGateBudget B := by
    have hu := smallAnswerWord_numInstr_le B (o.question p) hOut
    have hw : numInstr (w j) ≤ 3 * (8 * (n + numInstr B.circ) + 2) + 6 := nativeProjectedConjugationWord_size_le _ _ _ _ _ _
    unfold conjugationGateBudget
    omega
  have hs := conjugationCombination_switch_of_score S κ L bits first B prep decode ε η hChsh hScore hOut q hFit relation a b
    o (conjugationGateBudget B) w ((2 : ℂ) • D) (nativeProjectedConjugationWord_sum_run B p hOut wire block) hCap hHide
  change E (((2 : ℂ) • D) * U) ≤ 2 * E ((2 : ℂ) • D) + _ ∧
    E ((2 : ℂ) • D) ≤ 2 * E (((2 : ℂ) • D) * U) + _ at hs
  dsimp only [E] at hs
  rw [Matrix.smul_mul, sourceQuestionError_two_smul, sourceQuestionError_two_smul] at hs
  norm_num at hs
  exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩

end QSampVerif.HNTest
