import Theorems.Lem_QSampVerif_HNHonestConjugation
import Theorems.Lem_QSampVerif_HNHonestBellScores
import Theorems.Lem_QSampVerif_HNHonestCHSHScore
import Theorems.Lem_QSampVerif_HNCliffordScoreUpper

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval
open scoped Matrix Classical

noncomputable section

/-- All literal non-CHSH source choices pass with certainty. Every CHSH
choice attains the same optimal success probability. -/
theorem idealSourceScore_pointwise (c : SourceTestCoins) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) =
      if c.item = 4 then (1 / 2 : ℝ) + Real.sqrt 2 / 4 else 1 := by
  have hItem : c.item = 0 ∨ c.item = 1 ∨ c.item = 2 ∨ c.item = 3 ∨ c.item = 4 ∨ c.item = 5 := by omega
  rcases hItem with h | h | h | h | h | h
  · have he : sourceTrial c = cliffordGroup c := by simp [sourceTrial, cliffordTrial, h]
    simp [h]
    exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
      (idealCliffordGroup_perfect c) he.symm (cliffordTrial_withinFrame c)
  · simpa [h] using sourceTrial_bell_ideal c h
  · simpa [h] using sourceTrial_sign_ideal c h
  · simpa [h] using sourceTrial_mixed3_ideal c h
  · simpa [h] using sourceTrial_chsh_ideal c h
  · simpa [h] using sourceTrial_mixed5_ideal c h

/-- The expected score of the concrete honest native strategy under the
exact uniform sampler of Protocol 11. -/
theorem idealSourceScore_mean :
    (Fintype.card SourceTestCoins : ℝ)⁻¹ *
      (∑ c : SourceTestCoins, idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c)) =
      (22 + Real.sqrt 2) / 24 := by
  let f (i : Fin 6) (_x _y : Bool) : ℝ :=
    if i = 4 then 1 / 2 + Real.sqrt 2 / 4 else 1
  simp_rw [idealSourceScore_pointwise]
  change (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins, f c.item c.pairing c.component) = _
  rw [cliffordMainCoins_mean f, Fin.sum_univ_six]
  simp [f]
  ring

/-- A uniform per-trial implementation error transfers to the same additive
error in the full Clifford test. -/
theorem sourceScore_mean_close (score : SourceTestCoins → ℝ) (ε : ℝ)
    (hClose : ∀ c, |score c - idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c)| ≤ ε) :
    |(Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins, score c) -
      (22 + Real.sqrt 2) / 24| ≤ ε := by
  let card := (Fintype.card SourceTestCoins : ℝ)
  have hcard : 0 < card := by
    dsimp only [card]
    rw [← sourceCoinCount_eq_card]
    exact_mod_cast sourceCoinCount_pos
  rw [← idealSourceScore_mean, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard.le)]
  calc
    _ ≤ card⁻¹ * ∑ c : SourceTestCoins,
        |score c - idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c)| := by
      apply mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (inv_nonneg.mpr hcard.le)
    _ ≤ card⁻¹ * ∑ _c : SourceTestCoins, ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hClose c) (inv_nonneg.mpr hcard.le)
    _ = ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change card⁻¹ * (card * ε) = ε
      rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

/-- Honest CQ evaluation in the source experiment attains the ideal full
Clifford-test score up to the stated QFHE correctness error. -/
theorem realSourceScore_mean_close (S : QFHEScheme) (κ L : ℕ) (σ ε : ℝ)
    (hCorrect : S.CorrectWithin κ L σ ε) (hDepth : depth sourceCircuit.circ ≤ L)
    (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    |(Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins,
      S.realTest κ L sourceCircuit ((sourceTrial c).first.fixedCode (Question.frameWidth 9))
        (sourceEPR 11) (sourceReferenceEffect (sourceTrial c) (cliffordTrial_withinFrame c))) -
      (22 + Real.sqrt 2) / 24| ≤ ε := by
  apply sourceScore_mean_close
  intro c
  exact sourceRealTest_close S κ L σ ε hCorrect hDepth hSize (sourceTrial c) (cliffordTrial_withinFrame c)

end

end QSampVerif.HNTest.NativeMeasurement
