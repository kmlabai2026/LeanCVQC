import Theorems.Lem_QSampVerif_RSPHonestConcentration

set_option autoImplicit false

namespace QSampVerif

open scoped Classical

noncomputable section

private def rowSum (p : Fin 3 → ℝ) (n : ℕ) (F : (Fin n → Fin 3) → ℝ) : ℝ :=
  ∑ x, (∏ i, p (x i)) * F x

private abbrev consRow {n : ℕ} := @Fin.cons n (fun _ => Fin 3)

private def consRows (n : ℕ) : (Fin 3 × (Fin n → Fin 3)) ≃ (Fin (n + 1) → Fin 3) :=
  Fin.consEquiv (fun _ => Fin 3)

private theorem rowSum_succ (p : Fin 3 → ℝ) (n : ℕ) (F : (Fin (n + 1) → Fin 3) → ℝ) :
    rowSum p (n + 1) F = ∑ b : Fin 3, p b * rowSum p n (fun x => F (consRow b x)) := by
  unfold rowSum
  rw [← (consRows n).sum_comp (fun x => (∏ i, p (x i)) * F x), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [consRows, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  rfl

private theorem rowSum_bounds (p : Fin 3 → ℝ) (hp : ∀ b, 0 ≤ p b) (hMass : ∑ b, p b = 1)
    (n : ℕ) (F : (Fin n → Fin 3) → ℝ) (hF : ∀ x, F x ∈ Set.Icc 0 1) : rowSum p n F ∈ Set.Icc 0 1 := by
  induction n with
  | zero =>
    unfold rowSum
    simp only [Finset.prod_empty, Finset.univ_eq_empty, one_mul]
    rw [Fintype.sum_unique]
    exact hF _
  | succ n ih =>
    rw [rowSum_succ]
    constructor
    · exact Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (ih _ (fun x => hF (consRow b x))).1
    · rw [← hMass]
      exact Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (hp b) (ih _ (fun x => hF (consRow b x))).2

private def antiWin {n : ℕ} (F : (Fin n → Fin 3) → ℝ) : Prop :=
  ∀ x i, F (Function.update x i 2) ≤ F (Function.update x i 1)

private theorem conditional_row_antitone {n : ℕ} {F : (Fin (n + 1) → Fin 3) → ℝ}
    (hF : antiWin F) (b : Fin 3) : antiWin (fun x => F (consRow b x)) := by
  intro x i
  have hUpdate (j : Fin 3) : consRow b (Function.update x i j) = Function.update (consRow b x) i.succ j :=
    @Fin.cons_update n (fun _ => Fin 3) b x i j
  change F (consRow b (Function.update x i 2)) ≤ F (consRow b (Function.update x i 1))
  rw [hUpdate 2, hUpdate 1]
  exact hF _ _

private theorem rowSum_replace (p q : Fin 3 → ℝ) (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b)
    (hP : ∑ b, p b = 1) (hQ : ∑ b, q b = 1) (ε : ℝ)
    (hLocal : ∀ f : Fin 3 → ℝ, (∀ b, f b ∈ Set.Icc 0 1) → f 2 ≤ f 1 →
      (∑ b, p b * f b) ≤ (∑ b, q b * f b) + ε)
    (n : ℕ) (F : (Fin n → Fin 3) → ℝ) (hF : ∀ x, F x ∈ Set.Icc 0 1) (hAnti : antiWin F) :
    rowSum p n F ≤ rowSum q n F + n * ε := by
  induction n with
  | zero => simp [rowSum]
  | succ n ih =>
    rw [rowSum_succ p, rowSum_succ q]
    let G (b : Fin 3) := rowSum q n (fun x => F (consRow b x))
    have hG : ∀ b, G b ∈ Set.Icc 0 1 := fun b => rowSum_bounds q hq hQ n _ (fun x => hF (consRow b x))
    have hGW : G 2 ≤ G 1 := by
      unfold G rowSum
      apply Finset.sum_le_sum
      intro x _
      have hHead (b : Fin 3) : Function.update (consRow 0 x) 0 b = consRow b x :=
        @Fin.update_cons_zero n (fun _ => Fin 3) (0 : Fin 3) x b
      exact mul_le_mul_of_nonneg_left (by simpa only [hHead] using hAnti (consRow 0 x) 0)
        (Finset.prod_nonneg fun i _ => hq (x i))
    have hLocal' := hLocal G hG hGW
    have hRest : (∑ b, p b * rowSum p n (fun x => F (consRow b x))) ≤
        ∑ b, p b * (G b + n * ε) := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (ih _ (fun x => hF (consRow b x)) (conditional_row_antitone hAnti b)) (hp b)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP, one_mul] at hRest
    change _ ≤ (∑ b, q b * G b) + ((n + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

private theorem trialMass_bounds (u a : ℝ) (hu : u ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc 0 1) :
    (∀ b, 0 ≤ rspIdealTrialMass u a b) ∧ (∑ b, rspIdealTrialMass u a b = 1) := by
  constructor
  · intro b
    fin_cases b
    · exact hu.1
    · exact mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ha.2)
    · exact mul_nonneg (sub_nonneg.mpr hu.2) ha.1
  · rw [Fin.sum_univ_three]
    change u + (1 - u) * (1 - a) + (1 - u) * a = 1
    ring

private theorem one_trial_rejection {u q a ω εc εs : ℝ} (hu : u ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (hc : u ≤ q) (hce : q - u ≤ εc)
    (hse : ω - a ≤ εs) (hεs : 0 ≤ εs) (F : Fin 3 → ℝ)
    (hF : ∀ b, F b ∈ Set.Icc 0 1) (hAnti : F 2 ≤ F 1) :
    (∑ b, rspIdealTrialMass u a b * F b) ≤ (∑ b, rspIdealTrialMass q ω b * F b) + (εc + εs) := by
  let mix (x : ℝ) := (1 - x) * F 1 + x * F 2
  have hA : mix a - mix ω ≤ εs := by
    have hGap : 0 ≤ F 1 - F 2 := sub_nonneg.mpr hAnti
    have hOne : F 1 - F 2 ≤ 1 := by linarith only [(hF 1).2, (hF 2).1]
    have hB := (mul_le_mul_of_nonneg_right hse hGap).trans (mul_le_of_le_one_right hεs hOne)
    change (1 - a) * F 1 + a * F 2 - ((1 - ω) * F 1 + ω * F 2) ≤ εs
    linarith only [hB]
  have hMix : mix ω ≤ 1 := by
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hω.2) (hF 1).2
    have h₂ := mul_le_of_le_one_right hω.1 (hF 2).2
    unfold mix
    linarith
  have hDiff : (q - u) * (mix ω - F 0) ≤ εc := by
    have hB : mix ω - F 0 ≤ 1 := by linarith only [hMix, (hF 0).1]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hc) hB).trans hce
  have hTail := (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hu.2)).trans
    (mul_le_of_le_one_left hεs (by linarith only [hu.1] : 1 - u ≤ 1))
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change u * F 0 + (1 - u) * (1 - a) * F 1 + (1 - u) * a * F 2 ≤
    q * F 0 + (1 - q) * (1 - ω) * F 1 + (1 - q) * ω * F 2 + (εc + εs)
  dsimp only [mix] at hDiff hTail
  linarith only [hDiff, hTail]

/-- Literal finite-coin source counters have the same two concentration bounds,
up to one dyadic keep error and one score loss per independent attempt. The
score probability only needs a lower bound. -/
theorem rspRoundedHonestRejection_le (C₀ K d bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K)
    (ω actual error : ℝ) (hω : ω ∈ Set.Icc 0 1) (hActual : actual ∈ Set.Icc 0 1)
    (hErr : 0 ≤ error) (hWin : ω - actual ≤ error) :
    let N := rspAttemptCount C₀ K d
    let δ := rspScoreTolerance C₀ K d
    let u := (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ) ^ bits
    (∑ x : Fin N → Fin 3,
      if δ * N < (∑ i, rspIdealDeficit ω (x i)) ∨ (∑ i, rspIdealKeep (x i)) < (K : ℝ)
        then ∏ i, rspIdealTrialMass u actual (x i) else 0) ≤
      Real.exp (-(d : ℝ) / 8) + Real.exp (-(9 * (K : ℝ) / 8)) + N * (((2 : ℝ) ^ bits)⁻¹ + error) := by
  let N := rspAttemptCount C₀ K d
  let δ := rspScoreTolerance C₀ K d
  let u := (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ) ^ bits
  let q := rspKeepProbability C₀ K d
  let err := ((2 : ℝ) ^ bits)⁻¹
  let reject (x : Fin N → Fin 3) := δ * N < (∑ i, rspIdealDeficit ω (x i)) ∨ (∑ i, rspIdealKeep (x i)) < (K : ℝ)
  let F (x : Fin N → Fin 3) : ℝ := if reject x then 1 else 0
  have hF (x : Fin N → Fin 3) : F x ∈ Set.Icc 0 1 := by
    unfold F; split <;> simp
  have hMon : antiWin F := by
    intro x i
    have hKeep : (∑ j, rspIdealKeep (Function.update x i 2 j)) = ∑ j, rspIdealKeep (Function.update x i 1 j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j; simp only [Function.update_self]; rfl
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hDeficit : (∑ j, rspIdealDeficit ω (Function.update x i 2 j)) ≤ ∑ j, rspIdealDeficit ω (Function.update x i 1 j) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = i
      · subst j; simp only [Function.update_self]; change ω - 1 ≤ ω; linarith
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    by_cases h : reject (Function.update x i 2)
    · have hh : reject (Function.update x i 1) := h.elim (fun hs => .inl (hs.trans_le hDeficit))
        (fun hs => .inr (hKeep ▸ hs))
      simp [F, h, hh]
    · exact (show F (Function.update x i 2) = 0 by simp [F, h]) ▸ (hF _).1
  have hRound : u ≤ q ∧ q - u < err := rspKeepThreshold_error C₀ K d bits hC₀ hd hdK
  have hq : q ∈ Set.Icc 0 1 := by
    refine ⟨by unfold q rspKeepProbability; positivity, ?_⟩
    have hD : 0 < rspKeepDenominator C₀ K d := pow_pos (rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK) _
    change (rspKeepNumerator K d : ℝ) / (rspKeepDenominator C₀ K d : ℝ) ≤ 1
    exact (div_le_one (by exact_mod_cast hD)).mpr (by exact_mod_cast rspKeepNumerator_le_denominator C₀ K d hC₀ hdK)
  have hu : u ∈ Set.Icc 0 1 := ⟨by unfold u; positivity, hRound.1.trans hq.2⟩
  obtain ⟨hp, hP⟩ := trialMass_bounds u actual hu hActual
  obtain ⟨hQ₀, hQ⟩ := trialMass_bounds q ω hq hω
  have hApprox := rowSum_replace (rspIdealTrialMass u actual) (rspIdealTrialMass q ω) hp hQ₀ hP hQ (err + error)
    (one_trial_rejection hu hω hRound.1 hRound.2.le hWin hErr) N F hF hMon
  have hIdeal := rspIdealHonestRejection_le C₀ K d hC₀ hd hdK ω hω
  have hRows (p : Fin 3 → ℝ) : rowSum p N F = ∑ x, if reject x then ∏ i, p (x i) else 0 := by
    unfold rowSum F
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp
  rw [hRows, hRows] at hApprox
  exact hApprox.trans (add_le_add_left hIdeal _)

end

end QSampVerif
