import Theorems.Lem_QSampVerif_HNControlXSoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable abbrev conjugateTrialLoss {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (p q : ParityLabel 9) (j : Fin 4) (b wrap : Bool) : ℝ :=
  let ψ := runLayered prep (zeroState n)
  let T := wrapConsistency (conjugateCharacterization p q j b) wrap false
  bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ

theorem conjugateTrialLoss_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (relation : Fin 3) (a b : Qubits 9) (j : Fin 4) (takeB wrap : Bool) :
    let p := sourceConjugationLabels relation a b
    conjugateTrialLoss S κ L first B prep decode p.1 p.2.1 j takeB wrap ≤ sourceLocalLoss bits ε η := by
  let p := sourceConjugationLabels relation a b
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  let cs : CommutationCoins := ⟨false, 0, 0, false, false, false⟩
  let coin : ConjugationCoins := ⟨1, 0, cs, j, takeB, 0, wrap, false⟩
  obtain ⟨c, hc, he⟩ := sourceTrial_conjugationLeaf (sampleSourceCoins 0 (fun i => i.elim0)) relation a b coin
  exact ⟨c, by rw [hc]; decide, by simpa [conjugation, coin, p] using he⟩

theorem parityReport_single {w : ℕ} (j : Fin w) :
    parityReport (([j] : List (Fin w)).map Fin.val) = fun s => s.getD j.val false := by
  funext s
  simp [parityReport]

private def conjugateMarginalSlot (takeB control : Bool) : Fin 4 :=
  if control then 3 else if takeB then 1 else 0

private theorem conjugateMarginal_check (p q : ParityLabel 9) (takeB control : Bool) (lab raw : Str)
    (h : (conjugateCharacterization p q (conjugateMarginalSlot takeB control) takeB).acceptsReport lab raw = true) :
    raw.getD control.toNat false = reportBit lab := by
  unfold Trial.acceptsReport at h
  rw [Trial.accepts, Bool.and_eq_true] at h
  have hRead : (lab.take 1).getD 0 false = (raw.take 2).getD control.toNat false := by
    cases takeB <;> cases control <;> exact beq_iff_eq.mp h.2
  rw [reportPrefix_getD lab 0 1 (by decide), reportPrefix_getD raw control.toNat 2 (by cases control <;> decide)] at hRead
  exact hRead.symm

/-- The A/Z or B/Z joint report has the same two marginal observables as the
two corresponding one-bit questions, in the source defect uniformly over
the hidden first question. -/
theorem conjugateMarginal_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (p r : ParityLabel 9)
    (takeB control : Bool) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (hLoss : ∀ wrap, conjugateTrialLoss S κ L first B prep decode p r (conjugateMarginalSlot takeB control) takeB wrap ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η) :
    let T := conjugateCharacterization p r (conjugateMarginalSlot takeB control) takeB
    let U := smallAnswerMatrix B T.first
    let V := B.responseSign T.second.code (fun s => s.getD control.toNat false)
    sourceQuestionError S κ L first prep q (U - V) ≤ 16 * ε + 4 * η := by
  let T := conjugateCharacterization p r (conjugateMarginalSlot takeB control) takeB
  let m₁ : List (Fin B.outW.length) := [⟨0, by omega⟩]
  let m₂ : List (Fin B.outW.length) := [⟨control.toNat, by cases control <;> simp_all <;> omega⟩]
  have hBits : T.first.answerBits = 1 := rfl
  have hSize : numInstr (B.nativeParityReflection T.first.code m₁) +
      numInstr (B.nativeParityReflection T.second.code m₂) ≤ largeParityGateBudget B := by
    have h₁ := B.nativeParityReflection_numInstr_le T.first.code m₁
    have h₂ := B.nativeParityReflection_numInstr_le T.second.code m₂
    have hLen₁ : m₁.length = 1 := rfl
    have hLen₂ : m₂.length = 1 := rfl
    rw [hLen₁] at h₁
    rw [hLen₂] at h₂
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  have hRead₁ : parityReport (m₁.map Fin.val) = reportBit := parityReport_head _
  have hRead₂ : parityReport (m₂.map Fin.val) = fun s => s.getD control.toNat false := parityReport_single _
  have h := sourceCrossConsistency_of_hiding S κ L first B prep decode T ε η (largeParityGateBudget B) q hFit
    (by change 0 ≤ 3; decide) m₁ m₂
    (by rw [hRead₁]; exact firstMarginal_reportBit_check T hBits)
    (by rw [hRead₁, hRead₂]; exact conjugateMarginal_check p r takeB control)
    (hLoss true) (hLoss false) hSize hHide
  rw [hRead₁, hRead₂] at h
  exact h

def conjugateConditionAgrees (takeB : Bool) (lab raw : Str) : Bool :=
  (takeB != raw.getD 1 false) || (reportBit lab == reportBit raw)

private theorem conjugateCondition_check (p r : ParityLabel 9) (takeB : Bool) (lab raw : Str)
    (h : (conjugateCharacterization p r 2 takeB).acceptsReport lab raw = true) :
    conjugateConditionAgrees takeB lab raw = true := by
  unfold Trial.acceptsReport at h
  rw [Trial.accepts, Bool.and_eq_true] at h
  have he : ((takeB != (raw.take 2).getD 1 false) ||
      ((lab.take 1).getD 0 false == (raw.take 2).getD 0 false)) = true := h.2
  rw [reportPrefix_getD raw 1 2 (by decide), reportPrefix_getD raw 0 2 (by decide),
    reportPrefix_getD lab 0 1 (by decide)] at he
  exact he

/-- The actual conditioned verifier comparison bounds the wrong joint
cell mass on the encrypted conjugation question. -/
theorem conjugateCondition_mismatch_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (p r : ParityLabel 9) (takeB : Bool) :
    let ℓ := Question.frameWidth 9
    let T := conjugateCharacterization p r 2 takeB
    let q := T.first.fixedCode ℓ
    let ψ := runLayered prep (zeroState n)
    (∑ rec : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - B.responseEffect T.second.code (conjugateConditionAgrees takeB
        (decodedLabel S κ L ℓ rec q decode))) *ᵥ compiledCHSHFirstState S κ L ℓ first q ψ rec)) ≤
        conjugateTrialLoss S κ L first B prep decode p r 2 takeB false := by
  let ℓ := Question.frameWidth 9
  let T := conjugateCharacterization p r 2 takeB
  have h := fixedTrial_mismatch_defect_le T S κ L ℓ first B (runLayered prep (zeroState n)) decode
    (conjugateConditionAgrees takeB) (conjugateCondition_check p r takeB)
  dsimp only [fixedFirstState] at h
  rw [sourceQuestion_frame_length T.first (by change 0 ≤ 3; decide)] at h
  exact h

end QSampVerif.HNTest
