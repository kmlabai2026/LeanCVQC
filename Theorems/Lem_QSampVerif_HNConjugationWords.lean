import Theorems.Lem_QSampVerif_HNConjugationSwitching
import Theorems.Lem_QSampVerif_HNControlledCombination

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def conjugationWordMatrix {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) :
    List ConjugationObservable → Matrix (Qubits n) (Qubits n) ℂ
  | [] => 1
  | o :: os => smallAnswerMatrix B (o.question p) * conjugationWordMatrix B p os

def nativeConjugationWord {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) (h : 0 < B.outW.length) :
    List ConjugationObservable → Layered n
  | [] => []
  | o :: os => nativeConjugationWord B p h os ++ smallAnswerWord B (o.question p) h

theorem nativeConjugationWord_run {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) (h : 0 < B.outW.length)
    (os : List ConjugationObservable) (z : QState n) :
    runLayered (nativeConjugationWord B p h os) z = conjugationWordMatrix B p os *ᵥ z := by
  induction os with
  | nil => exact (Matrix.one_mulVec z).symm
  | cons o os ih =>
    change runLayered (nativeConjugationWord B p h os ++ smallAnswerWord B (o.question p) h) z = _
    rw [show runLayered (nativeConjugationWord B p h os ++ smallAnswerWord B (o.question p) h) z =
      runLayered (smallAnswerWord B (o.question p) h) (runLayered (nativeConjugationWord B p h os) z) from List.foldl_append,
      ih, smallAnswerWord_run, Matrix.mulVec_mulVec]
    rfl

theorem nativeConjugationWord_size_le {n : ℕ} (B : RoundStep n) (p : ConjugationLabels) (h : 0 < B.outW.length)
    (os : List ConjugationObservable) : numInstr (nativeConjugationWord B p h os) ≤
      os.length * (8 * (n + numInstr B.circ) + 2) := by
  induction os with
  | nil => exact Nat.zero_le _
  | cons o os ih =>
    have ho := smallAnswerWord_numInstr_le B (o.question p) h
    have hAppend (u v : Layered n) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
    change numInstr (nativeConjugationWord B p h os ++ smallAnswerWord B (o.question p) h) ≤
      (os.length + 1) * (8 * (n + numInstr B.circ) + 2)
    rw [hAppend, Nat.add_mul, one_mul]
    exact Nat.add_le_add ih ho

def conjugationGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  largeParityGateBudget B + 8 * (8 * (n + numInstr B.circ) + 2) + 6

theorem conjugation_product_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (conjugationGateBudget B) η)
    (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (u v : List ConjugationObservable) (hLen : u.length + v.length ≤ 6)
    (o : ConjugationObservable) :
    let p := sourceConjugationLabels relation a b
    let D := conjugationWordMatrix B p u - conjugationWordMatrix B p v
    let U := smallAnswerMatrix B (o.question p)
    let E := sourceQuestionError S κ L first prep q
    E (D * U) ≤ 2 * E D + 32 * sourceLocalLoss bits ε η + 12 * η := by
  let p := sourceConjugationLabels relation a b
  let U := nativeConjugationWord B p hOut u
  let V := nativeConjugationWord B p hOut v
  let D := conjugationWordMatrix B p u - conjugationWordMatrix B p v
  have hRun (z : QState n) : runLayered U z - runLayered V z = D *ᵥ z := by
    simp only [U, V, D, nativeConjugationWord_run, Matrix.sub_mulVec]
  have hCap : numInstr U + numInstr V + 2 * numInstr (smallAnswerWord B (o.question p) hOut) ≤ conjugationGateBudget B := by
    have hu : numInstr U ≤ u.length * (8 * (n + numInstr B.circ) + 2) := nativeConjugationWord_size_le _ _ _ _
    have hv : numInstr V ≤ v.length * (8 * (n + numInstr B.circ) + 2) := nativeConjugationWord_size_le _ _ _ _
    have ho := smallAnswerWord_numInstr_le B (o.question p) hOut
    have hSum := Nat.mul_le_mul_right (8 * (n + numInstr B.circ) + 2) hLen
    rw [Nat.add_mul] at hSum
    unfold conjugationGateBudget
    omega
  exact conjugationDifference_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hOut q hFit relation a b o
    (conjugationGateBudget B) U V D hRun hCap hHide

theorem controlledComparison_insert_productX_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) :
    let p := sourceConjugationLabels relation a b
    let D := controlledComparisonMatrix B p.1 p.2.1
    let U := smallAnswerMatrix B (ConjugationObservable.productX.question p)
    let E := sourceQuestionError S κ L first prep q
    E (D * U) ≤ 2 * E D + 128 * sourceLocalLoss bits ε η + 48 * η := by
  let p := sourceConjugationLabels relation a b
  let U := smallAnswerMatrix B (ConjugationObservable.productX.question p)
  let D := controlledComparisonMatrix B p.1 p.2.1
  let w := controlledCombinationWords B p.1 p.2.1 wire hOut ∘ bitsEquivFin 3
  have hRun (ψ : QState n) : (∑ j, runLayered (w j) ψ) = ((2 : ℂ) • D) *ᵥ ψ :=
    ((bitsEquivFin 3).sum_comp (fun j => runLayered (controlledCombinationWords B p.1 p.2.1 wire hOut j) ψ)).trans
      (controlledCombinationWords_run B p.1 p.2.1 wire hOut ψ)
  have hCap (j : Qubits 3) : numInstr (smallAnswerWord B (ConjugationObservable.productX.question p) hOut) +
      numInstr (w j) ≤ conjugationGateBudget B := by
    have hu := smallAnswerWord_numInstr_le B (ConjugationObservable.productX.question p) hOut
    have hw : numInstr (w j) ≤ controlledCombinationGateCap B :=
      controlledCombinationWords_size_le B p.1 p.2.1 wire hOut (bitsEquivFin 3 j)
    unfold controlledCombinationGateCap at hw
    unfold conjugationGateBudget
    omega
  have hs := (conjugationCombination_switch_of_score S κ L bits first B prep decode ε η hChsh hScore hOut q hFit relation a b
    .productX (conjugationGateBudget B) w ((2 : ℂ) • D) hRun hCap hHide).1
  change sourceQuestionError S κ L first prep q (((2 : ℂ) • D) * U) ≤ _ at hs
  rw [Matrix.smul_mul, sourceQuestionError_two_smul, sourceQuestionError_two_smul] at hs
  norm_num at hs
  linarith only [hs]

end QSampVerif.HNTest
