import Theorems.Lem_QSampVerif_HNCliffordScoreUpper

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

theorem fixedTrial_score_short_readout {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (h : second.outW.length < T.second.answerBits) :
    (T.questionSet width decode).testScore S κ L first second ψ = 0 := by
  have hReject (a : Str) (r : Qubits second.outW.length) : T.acceptsReport a (List.ofFn r) = false := by
    simp [Trial.acceptsReport, Trial.accepts, Nat.not_le.mpr h]
  rw [fixedTrial_score_expand (decode := decode)]
  simp only [fixedTrialBranchScore, hReject, Bool.false_eq_true, if_false, Finset.sum_const_zero, mul_zero]

private theorem wrappedMixed_answerBits (w : Axis) (axes : Fin 9 → Axis) (c b : Bool) :
    (wrapConsistency (mixedBasis w axes) c b).second.answerBits = 9 := by
  cases c <;> cases b <;> rfl

theorem sourceTrial_second_answerBits_of_nonGroup (c : SourceTestCoins) (h : c.item ≠ 0) :
    (sourceTrial c).second.answerBits = 9 := by
  unfold sourceTrial cliffordTrial
  rw [if_neg h]
  split
  · rfl
  · split
    · rfl
    · split
      · exact wrappedMixed_answerBits _ _ _ _
      · split
        · rfl
        · exact wrappedMixed_answerBits _ _ _ _

/-- A second register shorter than nine bits can only score on the group
item. This also handles a strategy with an empty second readout. -/
theorem sampledCliffordScore_short_readout {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder) (h : second.outW.length < 9) :
    sampledCliffordScore S κ L (bits + 120) first second ψ decode ≤
      (1 / 6 + ((2 : ℝ) ^ bits)⁻¹) * bornWeight ψ := by
  let f (i : Fin 6) (_ _ : Bool) : ℝ := if i = 0 then bornWeight ψ else 0
  have hPoint (c : SourceTestCoins) :
      ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ ≤
        f c.item c.pairing c.component := by
    by_cases hc : c.item = 0
    · simpa only [f, hc, if_true] using
        ((sourceTrial c).questionSet _ decode).testScore_bounds S κ L first second ψ |>.2
    · have hz := fixedTrial_score_short_readout (sourceTrial c) S κ L (Question.frameWidth 9) first second ψ decode
        (by rwa [sourceTrial_second_answerBits_of_nonGroup c hc])
      simp [f, hc, hz]
  have hid : idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode ≤ bornWeight ψ / 6 := by
    unfold idealCliffordScore
    calc
      _ ≤ (Fintype.card SourceTestCoins : ℝ)⁻¹ * ∑ c : SourceTestCoins, f c.item c.pairing c.component :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hPoint c) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = _ := by
        rw [cliffordMainCoins_mean, Fin.sum_univ_six]
        simp [f]
        ring
  have hSample := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first second ψ decode)).2
  linarith

end QSampVerif.HNTest
