import Theorems.Lem_QSampVerif_HNCommutationSoundness
import Theorems.Lem_QSampVerif_HNMagicSquareSoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def sourceLocalLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  (sourceCoinCount : ℝ) * (6 * (ε + ((2 : ℝ) ^ bits)⁻¹) + η / (4 * Real.sqrt 2))

theorem supportedSourceTrial_loss_le {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (T : Trial 9) (hSupport : ∃ c : SourceTestCoins, c.item ≠ 4 ∧ sourceTrial c = T) :
    let ψ := runLayered prep (zeroState n)
    bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤
      sourceLocalLoss bits ε η := by
  obtain ⟨c, hc, rfl⟩ := hSupport
  let ψ := runLayered prep (zeroState n)
  have hψ : bornWeight ψ = 1 := (runLayered_preserves_born_weight _ _).trans (bornWeight_zeroState _)
  change bornWeight ψ - ((sourceTrial c).questionSet _ decode).testScore S κ L first B ψ ≤ _
  rw [hψ]
  exact sourceTrial_defect_le S κ L bits first B ψ hψ η ε hChsh decode hScore c hc

/-- A high literal Clifford score bounds the commutation or anticommutation
defect of any small-answer parity pair, on every framed source question. -/
theorem smallParity_relation_error {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η)
    (wire : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i j : Fin 3) (h : j ≠ i) (a b : Qubits 9) :
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group i), a))))
    let V := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group j), b))))
    sourceQuestionError S κ L first prep q (U * V - answerSign (dotBits a b) • (V * U)) ≤
      5184 * sourceLocalLoss bits ε η + 704 * η := by
  let δ := sourceLocalLoss bits ε η
  let ψ := runLayered prep (zeroState n)
  let A : Small 9 := .parity (.pure (sourceAxes group i), a)
  let D : Small 9 := .parity (.pure (sourceAxes group j), b)
  let U := smallAnswerMatrix B (.small (.small A))
  let V := smallAnswerMatrix B (.small (.small D))
  let seed := sampleSourceCoins 0 (fun x => x.elim0)
  have hLoss (T : Trial 9) (hSupport : ∃ c : SourceTestCoins, c.item = 0 ∧ sourceTrial c = T) :
      bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ δ := by
    obtain ⟨c, hc, hT⟩ := hSupport
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore T
    exact ⟨c, by rw [hc]; decide, hT⟩
  change sourceQuestionError S κ L first prep q (U * V - answerSign (dotBits a b) • (V * U)) ≤ 5184 * δ + 704 * η
  cases hDot : dotBits a b
  · have hCom (pick : Bool) :
        bornWeight ψ - ((commutation A D pick).questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ δ := by
      apply hLoss
      let cc : CommutationCoins := ⟨pick, 0, 0, false, false, false⟩
      obtain ⟨c, hc, he⟩ := sourceTrial_relation seed group i j h a b cc
      exact ⟨c, hc, by simpa only [hDot, Bool.false_eq_true, if_false, cc, wrapConsistency] using he⟩
    have hCommutator := commutation_error_of_hiding S κ L first B prep A D hOut q hFit decode δ η hCom hHide
    change sourceQuestionError S κ L first prep q (U * V - V * U) ≤ 128 * δ + 4 * η at hCommutator
    have hδ : 0 ≤ δ := (sub_nonneg.mpr (((commutation A D false).questionSet _ decode).testScore_bounds
      S κ L first B ψ).2).trans (hCom false)
    simp only [answerSign, Bool.false_eq_true, if_false, one_smul]
    linarith
  · have hAnti (col : Bool) (line slot : Fin 3) :
        magicTrialLoss S κ L first B prep A D col line slot decode ≤ δ := by
      apply hLoss
      let cc : CommutationCoins := ⟨false, if col then slot else line, if col then line else slot, col, false, false⟩
      obtain ⟨c, hc, he⟩ := sourceTrial_relation seed group i j h a b cc
      refine ⟨c, hc, ?_⟩
      cases col <;> simpa only [hDot, if_true, Bool.false_eq_true, if_false, cc, wrapConsistency, magicLineTrial] using he
    have hAntiCommutator := magicSquare_anticommutator_of_hiding S κ L first B prep A D wire hOut q hFit decode δ η
      hAnti hHide
    simpa only [answerSign, if_true, neg_one_smul, sub_neg_eq_add] using hAntiCommutator

end QSampVerif.HNTest
