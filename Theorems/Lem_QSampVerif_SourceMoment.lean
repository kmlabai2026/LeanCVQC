import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Solutions.Sol_QSampVerif_lemma_3_18

set_option autoImplicit false

namespace QSampVerif

/-- Given one exact-drift transition of the source counter process, the failure-count weight is
compensated by the improvement in the test-score weight. The remaining factor is the centered
three-point test moment. This is the one-step estimate in Section 12. -/
theorem sourceMoment_one_step (q w ω p rC L s v : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hω : ω ≤ 1) (hw : w ≤ ω)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvBound : v ≤ Real.log 2)
    (hp : p ≤ rC * (ω - w)) (hCost : rC * (Real.exp s - 1) ≤ L)
    (hBalance : (1 - q) * v = 2 * q * L) :
    q * (1 + p * (Real.exp s - 1)) +
        (1 - q) * ((1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω))) ≤
      q + (1 - q) * ((1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω))) := by
  have hCostNonneg : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  have hDeficit : 0 ≤ ω - w := sub_nonneg.mpr hw
  have hpCost : p * (Real.exp s - 1) ≤ L * (ω - w) := by
    calc
      _ ≤ (rC * (ω - w)) * (Real.exp s - 1) := mul_le_mul_of_nonneg_right hp hCostNonneg
      _ = (rC * (Real.exp s - 1)) * (ω - w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCost hDeficit
  have hExpHalf : (1 / 2 : ℝ) ≤ Real.exp (-v) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-(Real.log 2)) by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]]
    exact Real.exp_le_exp.mpr (neg_le_neg hvBound)
  have hSmallExp : (1 / 2 : ℝ) ≤ Real.exp (-v * ω) :=
    hExpHalf.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hGap : v / 2 ≤ Real.exp (v * (1 - ω)) - Real.exp (-v * ω) := by
    rw [show v * (1 - ω) = -v * ω + v by ring, Real.exp_add, ← mul_sub_one]
    calc
      _ = (1 / 2 : ℝ) * v := by ring
      _ ≤ Real.exp (-v * ω) * v := mul_le_mul_of_nonneg_right hSmallExp hv
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp v]) (Real.exp_pos _).le
  have hCompensation : q * L ≤ (1 - q) * (Real.exp (v * (1 - ω)) - Real.exp (-v * ω)) := by
    calc
      q * L = (1 - q) * (v / 2) := by linarith only [hBalance]
      _ ≤ _ := mul_le_mul_of_nonneg_left hGap (sub_nonneg.mpr hq₁)
  let m := (1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω))
  let Δ := Real.exp (v * (1 - ω)) - Real.exp (-v * ω)
  have hTest : (1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω)) =
      m - Δ * (ω - w) := by dsimp [m, Δ]; ring
  calc
    _ ≤ q * (1 + L * (ω - w)) + (1 - q) * (m - Δ * (ω - w)) := by
      rw [hTest]
      gcongr
    _ = q + (1 - q) * m + (q * L - (1 - q) * Δ) * (ω - w) := by ring
    _ ≤ _ := by
      apply add_le_of_nonpos_right
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hCompensation) hDeficit

open MeasureTheory ProbabilityTheory

private lemma centered_bernoulli_exp_le (ω v : ℝ) (hω : ω ∈ Set.Icc 0 1) :
    (1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω)) ≤ Real.exp (v ^ 2 / 8) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨ω, hω⟩
  let μ : Measure ℝ := bernoulliMeasure (1 - ω) (-ω) p
  have hSupported : ∀ᵐ x ∂μ, x ∈ Set.Icc (-ω) (1 - ω) := by
    rw [ae_iff]
    change μ (Set.Icc (-ω) (1 - ω))ᶜ = 0
    have hLeft : -ω ∈ Set.Icc (-ω) (1 - ω) := ⟨le_rfl, by linarith⟩
    have hRight : 1 - ω ∈ Set.Icc (-ω) (1 - ω) := ⟨by linarith, le_rfl⟩
    classical
    simp [μ, bernoulliMeasure_apply p measurableSet_Icc.compl, hLeft, hRight]
  have hCentered : ∫ x, x ∂μ = 0 := by
    rw [show μ = bernoulliMeasure (1 - ω) (-ω) p from rfl, integral_bernoulliMeasure]
    change ω * (1 - ω) + (1 - ω) * (-ω) = 0
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (X := id) (μ := μ) measurable_id.aemeasurable hSupported hCentered).mgf_le v
  rw [mgf, show μ = bernoulliMeasure (1 - ω) (-ω) p from rfl, integral_bernoulliMeasure] at h
  rw [show (1 - ω) - (-ω) = 1 by ring] at h
  norm_num [p] at h
  rw [show -(v * ω) = -v * ω by ring, show 1 / 4 * v ^ 2 / 2 = v ^ 2 / 8 by ring,
    add_comm] at h
  exact h

/-- The centered three-outcome moment is a mixture of a constant zero increment and a
centered Bernoulli increment of range length one. -/
theorem sourceMoment_centered_mgf_le (q ω v : ℝ)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) :
    q + (1 - q) * ((1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω))) ≤
      Real.exp (v ^ 2 / 8) := by
  have hOne : 1 ≤ Real.exp (v ^ 2 / 8) := Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ = q * 1 + (1 - q) * ((1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω))) := by
      rw [mul_one]
    _ ≤ q * Real.exp (v ^ 2 / 8) + (1 - q) * Real.exp (v ^ 2 / 8) :=
      add_le_add (mul_le_mul_of_nonneg_left hOne hq.1)
        (mul_le_mul_of_nonneg_left (centered_bernoulli_exp_le ω v hω) (sub_nonneg.mpr hq.2))
    _ = _ := by ring

/-- The four ways a source attempt updates the projected failure count and test deficit. -/
inductive SourceAttempt where
  | keep | keepFailure | testLoss | testWin

namespace SourceAttempt

def failureIncrement : SourceAttempt → ℝ
  | .keepFailure => 1
  | _ => 0

def deficitIncrement (ω : ℝ) : SourceAttempt → ℝ
  | .testLoss => ω
  | .testWin => ω - 1
  | _ => 0

end SourceAttempt

/-- The exact conditional-drift moment bound of Section 12. The conditional-law
hypothesis specifies the test/keep and failure/win probabilities after each history.
It applies to the classical comparison experiment, including histories after abort. -/
theorem sourceMoment_exact_conditional_drift
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) (N : ℕ) (B D : ℕ → Ω → ℝ)
    (hB : ∀ n ≤ N, StronglyMeasurable[ℱ n] (B n))
    (hD : ∀ n ≤ N, StronglyMeasurable[ℱ n] (D n))
    (hB₀ : B 0 = 0) (hD₀ : D 0 = 0)
    (attempt : ℕ → Ω → SourceAttempt) (w pB : ℕ → Ω → ℝ)
    (q ω rC L s δ : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hω : ω ∈ Set.Icc 0 1) (hrC : 0 ≤ rC) (hs : 0 ≤ s)
    (hCost : rC * (Real.exp s - 1) ≤ L) (hvBound : 2 * q * L / (1 - q) ≤ Real.log 2)
    (hDrift : ∀ n < N, ∀ᵐ x ∂P,
      0 ≤ w n x ∧ w n x ≤ ω ∧ pB n x ∈ Set.Icc 0 1 ∧ pB n x ≤ rC * (ω - w n x))
    (hIncrements : ∀ n < N, ∀ᵐ x ∂P,
      B (n + 1) x - B n x = (attempt n x).failureIncrement ∧
      D (n + 1) x - D n x = (attempt n x).deficitIncrement ω)
    (hLaw : ∀ n < N, ∀ f : SourceAttempt → ℝ,
      P[fun x => f (attempt n x) | ℱ n] =ᵐ[P] fun x =>
        q * ((1 - pB n x) * f .keep + pB n x * f .keepFailure) +
          (1 - q) * ((1 - w n x) * f .testLoss + w n x * f .testWin)) :
    let v := 2 * q * L / (1 - q)
    ∫⁻ x in {x | D N x ≤ δ * N}, ENNReal.ofReal (Real.exp (s * B N x)) ∂P ≤
      ENNReal.ofReal (Real.exp (v * δ * N + N * v ^ 2 / 8)) := by
  dsimp only
  let v := 2 * q * L / (1 - q)
  let c : ℕ → ℝ := fun _ => Real.exp (v ^ 2 / 8)
  have hL := (mul_nonneg hrC (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs))).trans hCost
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hBalance : (1 - q) * v = 2 * q * L := by
    dsimp [v]
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr hq₁).ne']
  let f (a : SourceAttempt) := Real.exp (s * a.failureIncrement - v * a.deficitIncrement ω)
  let increment (n : ℕ) (x : Ω) :=
    Real.exp (s * (B (n + 1) x - B n x) - v * (D (n + 1) x - D n x))
  have hInc (n : ℕ) (hn : n < N) : increment n =ᵐ[P] fun x => f (attempt n x) := by
    filter_upwards [hIncrements n hn] with x hx
    simp only [increment, f, hx.1, hx.2]
  have hint (n : ℕ) (hn : n < N) : Integrable (increment n) P := by
    have hBn := (hB n hn.le).mono (ℱ.le n)
    have hBn' := (hB (n + 1) hn).mono (ℱ.le (n + 1))
    have hDn := (hD n hn.le).mono (ℱ.le n)
    have hDn' := (hD (n + 1) hn).mono (ℱ.le (n + 1))
    have hMeas : StronglyMeasurable (increment n) :=
      Real.continuous_exp.comp_stronglyMeasurable
        (((hBn'.sub hBn).const_mul s).sub ((hDn'.sub hDn).const_mul v))
    refine Integrable.of_bound hMeas.aestronglyMeasurable
      (f .keep + f .keepFailure + f .testLoss + f .testWin) ?_
    filter_upwards [hInc n hn] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hn (a : SourceAttempt) : 0 ≤ f a := (Real.exp_pos _).le
    cases attempt n x <;> linarith [hn .keep, hn .keepFailure, hn .testLoss, hn .testWin]
  have hStep (n : ℕ) (hn : n < N) : P[increment n | ℱ n] ≤ᵐ[P] fun _ => c (n + 1) := by
    have hLaw' := (condExp_congr_ae (m := ℱ n) (hInc n hn)).trans (hLaw n hn f)
    filter_upwards [hLaw', hDrift n hn] with x hx h
    rw [hx]
    have hLeft (p : ℝ) : (1 - p) * f .keep + p * f .keepFailure = 1 + p * (Real.exp s - 1) := by
      simp [f, SourceAttempt.failureIncrement, SourceAttempt.deficitIncrement]
      ring
    have hRight (w : ℝ) : (1 - w) * f .testLoss + w * f .testWin =
        (1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω)) := by
      simp only [f, SourceAttempt.failureIncrement, SourceAttempt.deficitIncrement, mul_zero, zero_sub]
      rw [show -(v * ω) = -v * ω by ring, show -(v * (ω - 1)) = v * (1 - ω) by ring]
    rw [hLeft, hRight]
    exact (sourceMoment_one_step q (w n x) ω (pB n x) rC L s v hq₀ hq₁.le hω.2 h.2.1 hs hv
      hvBound h.2.2.2 hCost hBalance).trans
        (sourceMoment_centered_mgf_le q ω v ⟨hq₀, hq₁.le⟩ hω)
  have hIncIntegrable (n : ℕ) (hn₁ : 1 ≤ n) (hnN : n ≤ N) :
      Integrable (fun x => Real.exp (s * (B n x - B (n - 1) x) -
        v * (D n x - D (n - 1) x))) P := by
    have h := hint (n - 1) (by omega)
    simpa only [increment, show n - 1 + 1 = n by omega] using h
  have hIncBound (n : ℕ) (hn₁ : 1 ≤ n) (hnN : n ≤ N) :
      P[fun x => Real.exp (s * (B n x - B (n - 1) x) -
        v * (D n x - D (n - 1) x)) | ℱ (n - 1)] ≤ᵐ[P] fun _ => c n := by
    have h := hStep (n - 1) (by omega)
    simpa only [increment, show n - 1 + 1 = n by omega] using h
  have hAcceptance : MeasurableSet[ℱ N] {x | D N x ≤ δ * N} :=
    measurableSet_le (hD N le_rfl).measurable measurable_const
  have hBound := (VerifiedMilestones.lemma_3_18 P ℱ N B D hB hD hB₀ hD₀ s v hs hv c
    (fun _ _ _ => Real.exp_pos _) hIncIntegrable hIncBound).2 (δ * N) _ hAcceptance (by rfl)
  have hCard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  have hProduct : ∏ i ∈ Finset.Icc 1 N, c i = Real.exp (N * v ^ 2 / 8) := by
    rw [show (∏ i ∈ Finset.Icc 1 N, c i) = Real.exp (v ^ 2 / 8) ^ N by
      simp only [c, Finset.prod_const, hCard], ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hProduct, ← Real.exp_add] at hBound
  change _ ≤ ENNReal.ofReal (Real.exp (v * δ * N + N * v ^ 2 / 8))
  rw [show v * δ * N = v * (δ * N) by ring]
  exact hBound

end QSampVerif
