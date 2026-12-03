import Theorems.Lem_QSampVerif_HNControlZTrials

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

inductive ConjugationObservable
  | a | b | r | controlled | controlX | controlZ | productX
  deriving DecidableEq

abbrev ConjugationLabels := ParityLabel 9 × ParityLabel 9 × ParityLabel 9

def ConjugationObservable.label (p : ConjugationLabels) : ConjugationObservable → Small 9
  | .a => .parity p.1
  | .b => .parity p.2.1
  | .r => .parity p.2.2
  | .controlled => .conjugate p.1 p.2.1
  | .controlX => .auxiliaryX
  | .controlZ => .auxiliaryZ
  | .productX => .productX p.2.2

def ConjugationObservable.question (p : ConjugationLabels) (o : ConjugationObservable) : Question 9 :=
  .small (.small (o.label p))

def conjugationCommutationPair (i : Fin 4) : ConjugationObservable × ConjugationObservable :=
  ![(.productX, .controlled), (.a, .controlX), (.b, .controlX), (.r, .controlZ)] i

private def conjugationCommutationSlot (i : Fin 4) : Fin 5 := ![0, 2, 3, 4] i

private theorem conjugationTrial_loss_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (relation : Fin 3) (a b : Qubits 9) (coin : ConjugationCoins) :
    let p := sourceConjugationLabels relation a b
    let T := conjugation p.1 p.2.1 p.2.2 coin
    let ψ := runLayered prep (zeroState n)
    bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ sourceLocalLoss bits ε η := by
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  obtain ⟨c, hc, he⟩ := sourceTrial_conjugationLeaf (sampleSourceCoins 0 (fun i => i.elim0)) relation a b coin
  exact ⟨c, by rw [hc]; decide, he⟩

/-- All four commutation clauses of every literal Protocol 4 instance. -/
theorem conjugationCommutator_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η)
    (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (i : Fin 4) :
    let p := sourceConjugationLabels relation a b
    let ⟨x, y⟩ := conjugationCommutationPair i
    let U := smallAnswerMatrix B (x.question p)
    let V := smallAnswerMatrix B (y.question p)
    sourceQuestionError S κ L first prep q (U * V - V * U) ≤ 128 * sourceLocalLoss bits ε η + 4 * η := by
  let p := sourceConjugationLabels relation a b
  let x := (conjugationCommutationPair i).1.label p
  let y := (conjugationCommutationPair i).2.label p
  have h := commutation_error_of_hiding S κ L first B prep x y hOut q hFit decode (sourceLocalLoss bits ε η) η
    (fun j => by
      let cs : CommutationCoins := ⟨j, 0, 0, false, false, false⟩
      let coin : ConjugationCoins := ⟨0, conjugationCommutationSlot i, cs, 0, false, 0, false, false⟩
      have hl := conjugationTrial_loss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b coin
      have he : conjugation p.1 p.2.1 p.2.2 coin = commutation x y j := by
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi with rfl | rfl | rfl | rfl <;> rfl
      change _ - ((conjugation p.1 p.2.1 p.2.2 coin).questionSet _ decode).testScore S κ L first B _ ≤ _ at hl
      rw [he] at hl
      exact hl) hHide
  exact h

theorem conjugationControl_anticommutator_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η)
    (wire : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) :
    let X := smallAnswerMatrix B (.small (.small .auxiliaryX))
    let Z := smallAnswerMatrix B (.small (.small .auxiliaryZ))
    sourceQuestionError S κ L first prep q (X * Z + Z * X) ≤ 5184 * sourceLocalLoss bits ε η + 704 * η := by
  apply magicSquare_anticommutator_of_hiding S κ L first B prep .auxiliaryX .auxiliaryZ wire hOut q hFit decode
    (sourceLocalLoss bits ε η) η _ hHide
  intro column line slot
  let p := sourceConjugationLabels relation a b
  let row := if column then slot else line
  let col := if column then line else slot
  let cs : CommutationCoins := ⟨false, row, col, column, false, false⟩
  let coin : ConjugationCoins := ⟨0, 1, cs, 0, false, 0, false, false⟩
  have hl := conjugationTrial_loss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b coin
  have he : conjugation p.1 p.2.1 p.2.2 coin = magicLineTrial .auxiliaryX .auxiliaryZ column line slot := by
    cases column <;> rfl
  change _ - ((conjugation p.1 p.2.1 p.2.2 coin).questionSet _ decode).testScore S κ L first B _ ≤ _ at hl
  rw [he] at hl
  exact hl

private def conjugationMarginalTrial (p : ConjugationLabels) : ConjugationObservable → Trial 9
  | .a => conjugateCharacterization p.1 p.2.1 0 false
  | .b => conjugateCharacterization p.1 p.2.1 1 true
  | .r => productXCharacterization p.2.2 0
  | .controlled => conjugateCharacterization p.1 p.2.1 2 false
  | .controlX => productXCharacterization p.2.2 1
  | .controlZ => conjugateCharacterization p.1 p.2.1 3 false
  | .productX => productXCharacterization p.2.2 2

private def conjugationMarginalCoins : ConjugationObservable → ConjugationCoins
  | .a => ⟨1, 0, ⟨false, 0, 0, false, false, false⟩, 0, false, 0, true, false⟩
  | .b => ⟨1, 0, ⟨false, 0, 0, false, false, false⟩, 1, true, 0, true, false⟩
  | .r => ⟨2, 0, ⟨false, 0, 0, false, false, false⟩, 0, false, 0, true, false⟩
  | .controlled => ⟨1, 0, ⟨false, 0, 0, false, false, false⟩, 2, false, 0, true, false⟩
  | .controlX => ⟨2, 0, ⟨false, 0, 0, false, false, false⟩, 0, false, 1, true, false⟩
  | .controlZ => ⟨1, 0, ⟨false, 0, 0, false, false, false⟩, 3, false, 0, true, false⟩
  | .productX => ⟨2, 0, ⟨false, 0, 0, false, false, false⟩, 0, false, 2, true, false⟩

/-- The single-bit marginal of Protocol 4 that licenses each right insertion. -/
theorem conjugationMarginal_mismatch_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (relation : Fin 3) (a b : Qubits 9) (o : ConjugationObservable) :
    let ℓ := Question.frameWidth 9
    let q := o.question (sourceConjugationLabels relation a b)
    let ψ := runLayered prep (zeroState n)
    (∑ rec : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - B.responseEffect q.code
        (fun z => decide (reportBit z = reportBit (decodedLabel S κ L ℓ rec (q.fixedCode ℓ) decode)))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ rec)) ≤ sourceLocalLoss bits ε η := by
  let p := sourceConjugationLabels relation a b
  let T := conjugationMarginalTrial p o
  let coin := conjugationMarginalCoins o
  have hAnswer : T.first.answerBits = 1 := by cases o <;> rfl
  have hFrame : T.first.jointSize ≤ 3 := by cases o <;> exact Nat.zero_le _
  have hQuestion : T.first = o.question p := by cases o <;> rfl
  have hTrial : conjugation p.1 p.2.1 p.2.2 coin = wrapConsistency T true false := by cases o <;> rfl
  have hl := conjugationTrial_loss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b coin
  change _ - ((conjugation p.1 p.2.1 p.2.2 coin).questionSet _ decode).testScore S κ L first B _ ≤ _ at hl
  rw [hTrial] at hl
  have h := (firstMarginal_reportBit_loss S κ L first B prep decode T hAnswer hFrame).trans hl
  rwa [hQuestion] at h

end QSampVerif.HNTest
