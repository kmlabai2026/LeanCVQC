import Theorems.Lem_QSampVerif_HNCombinationSwitching
import Theorems.Lem_QSampVerif_HNConjugationLeafSoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem conjugationCombination_switch_of_score {n k : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (o : ConjugationObservable) (gateCap : ℕ)
    (words : Qubits k → Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ z, (∑ j, runLayered (words j) z) = D *ᵥ z)
    (hSize : ∀ j, numInstr (smallAnswerWord B (o.question (sourceConjugationLabels relation a b)) hOut) +
      numInstr (words j) ≤ gateCap)
    (hHide : SourceCombinationHiding S κ L first prep k gateCap η) :
    let U := smallAnswerMatrix B (o.question (sourceConjugationLabels relation a b))
    let E := sourceQuestionError S κ L first prep q
    let loss := ((2 : ℝ) ^ k)^2 * (8 * sourceLocalLoss bits ε η + 3 * η)
    E (D * U) ≤ 2 * E D + loss ∧ E D ≤ 2 * E (D * U) + loss := by
  let w := o.question (sourceConjugationLabels relation a b)
  let mask : List (Fin B.outW.length) := [⟨0, hOut⟩]
  let ℓ := Question.frameWidth 9
  have hMatch := conjugationMarginal_mismatch_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b o
  have hW : w.jointSize ≤ 3 := Nat.zero_le _
  have h := sourceQuestionError_combination_switching S κ L first B prep words D hD q w hFit hW w.code mask
    gateCap (sourceLocalLoss bits ε η) η (fun rec => reportBit (decodedLabel S κ L ℓ rec (w.fixedCode ℓ) decode))
    (by rw [parityReport_head]; exact hMatch) hSize hHide
  dsimp only at h
  rw [parityReport_head] at h
  exact h

theorem conjugationDifference_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (o : ConjugationObservable) (gateCap : ℕ)
    (u v : Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ z, runLayered u z - runLayered v z = D *ᵥ z)
    (hSize : numInstr u + numInstr v +
      2 * numInstr (smallAnswerWord B (o.question (sourceConjugationLabels relation a b)) hOut) ≤ gateCap)
    (hHide : SourceDifferenceHiding S κ L first prep gateCap η) :
    let U := smallAnswerMatrix B (o.question (sourceConjugationLabels relation a b))
    let E := sourceQuestionError S κ L first prep q
    E (D * U) ≤ 2 * E D + 32 * sourceLocalLoss bits ε η + 12 * η := by
  let w := o.question (sourceConjugationLabels relation a b)
  let mask : List (Fin B.outW.length) := [⟨0, hOut⟩]
  let ℓ := Question.frameWidth 9
  have hMatch := conjugationMarginal_mismatch_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b o
  have hW : w.jointSize ≤ 3 := Nat.zero_le _
  have h := sourceQuestionError_native_switching S κ L first B prep u v D hD q w hFit hW w.code mask gateCap
    (sourceLocalLoss bits ε η) η (fun rec => reportBit (decodedLabel S κ L ℓ rec (w.fixedCode ℓ) decode))
    (by rw [parityReport_head]; exact hMatch) hSize hHide
  rw [parityReport_head] at h
  exact h

end QSampVerif.HNTest
