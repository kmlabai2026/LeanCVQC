import Theorems.Lem_QSampVerif_RSPAttemptParameters
import Theorems.Lem_QSampVerif_SourceMoment

set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

private theorem finiteProductTail_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (p : I → J → ℝ) (a : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (t s : ℝ) (hs : 0 ≤ s) :
    (∑ x : I → J, if t ≤ ∑ i, a i (x i) then ∏ i, p i (x i) else 0) ≤
      Real.exp (-s * t) * ∏ i, ∑ j, p i j * Real.exp (s * a i j) := by
  classical
  have hRow (x : I → J) : (if t ≤ ∑ i, a i (x i) then ∏ i, p i (x i) else 0) ≤
      Real.exp (-s * t) * (∏ i, p i (x i) * Real.exp (s * a i (x i))) := by
    by_cases h : t ≤ ∑ i, a i (x i)
    · rw [if_pos h, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
        mul_left_comm, ← Real.exp_add]
      have hExp : 1 ≤ Real.exp ((-s * t) + s * ∑ i, a i (x i)) :=
        Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left h hs])
      exact (mul_le_mul_of_nonneg_left hExp (Finset.prod_nonneg fun i _ => hp i (x i))).trans_eq' (mul_one _)
    · rw [if_neg h]
      exact mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ =>
        mul_nonneg (hp i (x i)) (Real.exp_nonneg _))
  calc
    _ ≤ ∑ x : I → J, Real.exp (-s * t) * (∏ i, p i (x i) * Real.exp (s * a i (x i))) :=
      Finset.sum_le_sum fun x _ => hRow x
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (Real.exp (-s * t) * ·) (Fintype.prod_sum (fun i j => p i j * Real.exp (s * a i j))).symm

/-- The finite ideal honest trial has three events, a keep, a lost test, and a won test. -/
noncomputable def rspIdealTrialMass (q ω : ℝ) : Fin 3 → ℝ := ![q, (1 - q) * (1 - ω), (1 - q) * ω]

noncomputable def rspIdealDeficit (ω : ℝ) : Fin 3 → ℝ := ![0, ω, ω - 1]

def rspIdealKeep : Fin 3 → ℝ := ![1, 0, 0]

private theorem rspIdealTrialMass_nonneg (q ω : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (o : Fin 3) :
    0 ≤ rspIdealTrialMass q ω o := by
  have hq₀ := hq.1
  have hq₁ := sub_nonneg.mpr hq.2
  have hω₀ := hω.1
  have hω₁ := sub_nonneg.mpr hω.2
  fin_cases o
  · exact hq₀
  · exact mul_nonneg hq₁ hω₁
  · exact mul_nonneg hq₁ hω₀

theorem rspIdealScoreTail_le (N : ℕ) (q ω δ : ℝ)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (hδ : 0 ≤ δ) :
    (∑ x : Fin N → Fin 3, if δ * N ≤ ∑ i, rspIdealDeficit ω (x i) then
      ∏ i, rspIdealTrialMass q ω (x i) else 0) ≤ Real.exp (-(2 * δ ^ 2 * N)) := by
  let p := rspIdealTrialMass q ω
  let a := rspIdealDeficit ω
  let s := 4 * δ
  have hs : 0 ≤ s := by unfold s; positivity
  have hM : (∑ o, p o * Real.exp (s * a o)) ≤ Real.exp (s ^ 2 / 8) := by
    have h := sourceMoment_centered_mgf_le q ω (-s) hq hω
    rw [Fin.sum_univ_three]
    change q * Real.exp (s * 0) + (1 - q) * (1 - ω) * Real.exp (s * ω) +
        (1 - q) * ω * Real.exp (s * (ω - 1)) ≤ _
    have he : s * (ω - 1) = -s * (1 - ω) := by ring
    rw [he, mul_zero, Real.exp_zero, mul_one, mul_assoc (1 - q), mul_assoc (1 - q), add_assoc, ← mul_add]
    simpa only [neg_sq, neg_neg] using h
  have hTail := finiteProductTail_le (fun _ : Fin N => p) (fun _ => a)
    (fun _ => rspIdealTrialMass_nonneg q ω hq hω) (δ * N) s hs
  calc
    _ ≤ _ := hTail
    _ ≤ Real.exp (-s * (δ * N)) * (Real.exp (s ^ 2 / 8)) ^ N := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∏ _ : Fin N, Real.exp (s ^ 2 / 8) :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun o _ => mul_nonneg (rspIdealTrialMass_nonneg q ω hq hω o) (by positivity))
            (fun _ _ => hM)
        _ = _ := by simp
    _ = Real.exp (-(2 * δ ^ 2 * N)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold s
      ring

theorem rspIdealKeepShortage_le (N K : ℕ) (q ω : ℝ)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (hMean : 4 * (K : ℝ) ≤ N * q) :
    (∑ x : Fin N → Fin 3, if (∑ i, rspIdealKeep (x i)) ≤ K then
      ∏ i, rspIdealTrialMass q ω (x i) else 0) ≤ Real.exp (-(9 * (K : ℝ) / 8)) := by
  let p := rspIdealTrialMass q ω
  have hExp : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).2
    linarith [Real.exp_one_gt_d9]
  have hM : (∑ o, p o * Real.exp (1 * -rspIdealKeep o)) ≤ Real.exp (-(3 / 5 : ℝ) * q) := by
    rw [Fin.sum_univ_three]
    change q * Real.exp (1 * -1) + (1 - q) * (1 - ω) * Real.exp (1 * -0) +
        (1 - q) * ω * Real.exp (1 * -0) ≤ _
    simp only [one_mul, neg_zero, Real.exp_zero, mul_one]
    have h := mul_le_mul_of_nonneg_left hExp hq.1
    linarith only [h, Real.add_one_le_exp (-(3 / 5 : ℝ) * q)]
  have hTail := finiteProductTail_le (fun _ : Fin N => p) (fun _ o => -rspIdealKeep o)
    (fun _ => rspIdealTrialMass_nonneg q ω hq hω) (-(K : ℝ)) 1 (by norm_num)
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff, neg_mul, one_mul, neg_neg] at hTail
  calc
    _ ≤ _ := hTail
    _ ≤ Real.exp (K : ℝ) * (Real.exp (-(3 / 5 : ℝ) * q)) ^ N := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∏ _ : Fin N, Real.exp (-(3 / 5 : ℝ) * q) := by
          apply Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun o _ =>
            mul_nonneg (rspIdealTrialMass_nonneg q ω hq hω o) (by positivity))
          intro _ _
          simpa only [one_mul] using hM
        _ = _ := by simp
    _ ≤ Real.exp (-(9 * (K : ℝ) / 8)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) K]

/-- The exact-coin ideal source has the two honest rejection bounds in the
paper. The tag check contributes no rejection on exact honest preparations. -/
theorem rspIdealHonestRejection_le (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K)
    (ω : ℝ) (hω : ω ∈ Set.Icc 0 1) :
    let q := rspKeepProbability C₀ K d
    let δ := rspScoreTolerance C₀ K d
    let N := rspAttemptCount C₀ K d
    (∑ x : Fin N → Fin 3,
      if δ * N < (∑ i, rspIdealDeficit ω (x i)) ∨ (∑ i, rspIdealKeep (x i)) < (K : ℝ)
      then ∏ i, rspIdealTrialMass q ω (x i) else 0) ≤
      Real.exp (-(d : ℝ) / 8) + Real.exp (-(9 * (K : ℝ) / 8)) := by
  let q := rspKeepProbability C₀ K d
  let δ := rspScoreTolerance C₀ K d
  let N := rspAttemptCount C₀ K d
  let E (x : Fin N → Fin 3) := ∑ i, rspIdealDeficit ω (x i)
  let H (x : Fin N → Fin 3) := ∑ i, rspIdealKeep (x i)
  let P (x : Fin N → Fin 3) := ∏ i, rspIdealTrialMass q ω (x i)
  have hDen : 0 < rspKeepDenominator C₀ K d :=
    pow_pos (rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK) _
  have hDenR : (0 : ℝ) < rspKeepDenominator C₀ K d := by exact_mod_cast hDen
  have hq : q ∈ Set.Icc 0 1 := by
    refine ⟨by unfold q rspKeepProbability; positivity, ?_⟩
    change (rspKeepNumerator K d : ℝ) / (rspKeepDenominator C₀ K d : ℝ) ≤ 1
    apply (div_le_iff₀ hDenR).2
    rw [one_mul]
    exact_mod_cast rspKeepNumerator_le_denominator C₀ K d hC₀ hdK
  have hδ : 0 ≤ δ := by unfold δ rspScoreTolerance; positivity
  have ⟨hMean, hTol⟩ := rspAttemptCount_honest_margins C₀ K d hC₀ hd hdK
  have hScore := rspIdealScoreTail_le N q ω δ hq hω hδ
  have hCount := rspIdealKeepShortage_le N K q ω hq hω hMean
  have hLocal (x : Fin N → Fin 3) :
      (if δ * N < E x ∨ H x < K then P x else 0) ≤
        (if δ * N ≤ E x then P x else 0) + (if H x ≤ K then P x else 0) := by
    have hP : 0 ≤ P x := Finset.prod_nonneg fun i _ => rspIdealTrialMass_nonneg q ω hq hω (x i)
    by_cases hs : δ * N ≤ E x <;> by_cases hc : H x ≤ K
    · simp only [hs, hc, if_true]
      split <;> linarith only [hP]
    · simp only [hs, hc, if_true, if_false, add_zero]
      split <;> linarith only [hP]
    · simp only [hs, hc, if_true, if_false, zero_add]
      split <;> linarith only [hP]
    · have hFail : ¬(δ * N < E x ∨ H x < K) := fun h => h.elim (fun h => hs h.le) (fun h => hc h.le)
      simp only [hFail, hs, hc, if_false, add_zero, le_refl]
  change (∑ x, if δ * N < E x ∨ H x < K then P x else 0) ≤ _
  calc
    _ ≤ (∑ x, if δ * N ≤ E x then P x else 0) + (∑ x, if H x ≤ K then P x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => hLocal x
    _ ≤ _ := add_le_add (hScore.trans (Real.exp_le_exp.mpr (by change (d : ℝ) / 8 ≤ _ at hTol; linarith only [hTol]))) hCount

end QSampVerif
