import Theorems.Lem_QSampVerif_CounterComparison

set_option autoImplicit false

namespace QSampVerif

/-- The score deficit determined by the test and win counters. -/
def SourceCounters.deficit {i K d : ℕ} (ω : ℝ) (x : SourceCounters i K d) : ℝ :=
  ω * x.tests.val - x.wins.val

/-- The accepted failure payoff, with score rejection and abort both assigned zero. -/
noncomputable def sourceAcceptedPayoff {i K d : ℕ} (ω s h : ℝ) (x : SourceCounters i K d) : ℝ :=
  if x.deficit ω ≤ h ∧ x.aborted = false then Real.exp (s * x.failures.val) else 0

private lemma sourceAcceptedPayoff_bounds {i K d : ℕ} (ω s h : ℝ) (hs : 0 ≤ s)
    (x : SourceCounters i K d) :
    sourceAcceptedPayoff ω s h x ∈ Set.Icc 0 (Real.exp (s * d)) := by
  have hCount : (x.failures.val : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ x.failures.isLt
  unfold sourceAcceptedPayoff
  split
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCount hs)⟩
  · exact ⟨le_rfl, (Real.exp_pos _).le⟩

private noncomputable def tiltedWeight {i K d : ℕ} (ω s v : ℝ) (x : SourceCounters i K d) : ℝ :=
  Real.exp (s * x.failures.val - v * x.deficit ω)

private noncomputable def attemptTilt (ω s v : ℝ) (a : SourceAttempt) : ℝ :=
  Real.exp (s * a.failureIncrement - v * a.deficitIncrement ω)

private lemma tiltedWeight_lawful {i K d : ℕ} (ω s v : ℝ) (x : SourceCounters i K d)
    (a : SourceAttempt) (y : SourceCounters (i + 1) K d) (h : x.Lawful a y) :
    tiltedWeight ω s v y = tiltedWeight ω s v x * attemptTilt ω s v a := by
  obtain ⟨hTests, hWins, _, hFails, _, _⟩ := h
  have hCount : (y.failures.val : ℝ) = x.failures.val + a.failureIncrement := by
    cases a <;> simp only [SourceAttempt.failureIncrement] <;> exact_mod_cast hFails
  have hDeficit : y.deficit ω = x.deficit ω + a.deficitIncrement ω := by
    cases a <;>
      simp only at hTests hWins <;>
      simp only [SourceAttempt.deficitIncrement, SourceCounters.deficit] <;>
      push_cast [hTests, hWins] <;> ring
  simp only [tiltedWeight, attemptTilt, ← Real.exp_add, hCount, hDeficit]
  congr 1
  ring

private lemma sum_attemptTilt (q w p ω s v : ℝ) :
    counterAttemptRate q w p .keep * attemptTilt ω s v .keep +
      counterAttemptRate q w p .keepFailure * attemptTilt ω s v .keepFailure +
      counterAttemptRate q w p .testLoss * attemptTilt ω s v .testLoss +
      counterAttemptRate q w p .testWin * attemptTilt ω s v .testWin =
    q * (1 + p * (Real.exp s - 1)) +
      (1 - q) * ((1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω))) := by
  simp only [counterAttemptRate, attemptTilt, SourceAttempt.failureIncrement,
    SourceAttempt.deficitIncrement, mul_zero, sub_zero, zero_sub, Real.exp_zero, mul_one]
  rw [show -(v * ω) = -v * ω by ring, show -(v * (ω - 1)) = v * (1 - ω) by ring]
  ring

private lemma tiltedCounter_row_le {i K d : ℕ} (x : SourceCounters i K d)
    (J : SourceAttempt → SourceCounters (i + 1) K d → ℝ) (q w p ω rC L s v : ℝ)
    (hLawful : ∀ a y, J a y ≠ 0 → x.Lawful a y)
    (hJoint : ∀ a, ∑ y, J a y = counterAttemptRate q w p a)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (hw : w ≤ ω)
    (hp : p ≤ rC * (ω - w)) (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : rC * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L) :
    ∑ y, eraseCounterAttempt J y * tiltedWeight ω s v y ≤
      tiltedWeight ω s v x * Real.exp (v ^ 2 / 8) := by
  have hForAttempt (a : SourceAttempt) :
      ∑ y, J a y * tiltedWeight ω s v y =
        counterAttemptRate q w p a * (tiltedWeight ω s v x * attemptTilt ω s v a) := by
    rw [← hJoint, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : J a y = 0
    · simp [h]
    · rw [tiltedWeight_lawful ω s v x a y (hLawful a y h)]
  simp only [eraseCounterAttempt, add_mul, Finset.sum_add_distrib, hForAttempt]
  calc
    _ = tiltedWeight ω s v x *
      (q * (1 + p * (Real.exp s - 1)) +
        (1 - q) * ((1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω)))) := by
      rw [← sum_attemptTilt]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sourceMoment_one_step q w ω p rC L s v hq.1 hq.2 hω.2 hw hs hv hvLog hp hCost hBalance).trans
        (sourceMoment_centered_mgf_le q ω v hq hω)) (Real.exp_pos _).le

private lemma counterKernel_dist {K d : ℕ} (μ : SourceCounters 0 K d → ℝ)
    (Kern : (i : ℕ) → SourceCounters i K d → SourceCounters (i + 1) K d → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hK : ∀ i x y, 0 ≤ Kern i x y) (hNorm : ∀ i x, ∑ y, Kern i x y = 1) (i : ℕ) :
    (∀ x, 0 ≤ runFiniteKernels μ Kern i x) ∧ (∑ x, runFiniteKernels μ Kern i x = 1) := by
  induction i with
  | zero => exact ⟨hμ, hμNorm⟩
  | succ i ih =>
    simp only [runFiniteKernels, applyFiniteKernel]
    refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (ih.1 x) (hK i x y), ?_⟩
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hNorm, mul_one, ih.2]

private lemma counterJoint_nonneg {K d : ℕ}
    (J : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hJ : ∀ i x a y, 0 ≤ J i x a y) (i : ℕ) (x : SourceCounters i K d)
    (y : SourceCounters (i + 1) K d) : 0 ≤ eraseCounterAttempt (J i x) y := by
  unfold eraseCounterAttempt
  exact add_nonneg (add_nonneg (add_nonneg (hJ i x _ y) (hJ i x _ y)) (hJ i x _ y)) (hJ i x _ y)

private lemma counterJoint_norm {K d : ℕ}
    (J : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (q : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hJoint : ∀ i x a, ∑ y, J i x a y = counterAttemptRate q (w i x) (p i x) a)
    (i : ℕ) (x : SourceCounters i K d) : ∑ y, eraseCounterAttempt (J i x) y = 1 := by
  simp only [eraseCounterAttempt, Finset.sum_add_distrib, hJoint, counterAttemptRate]
  ring

/-- Finite-kernel form of the exact conditional-drift moment bound. It uses the same
one-step compensation and centered moment estimates as the filtration proof. -/
theorem sourceMoment_finite_kernel {K d : ℕ} (N : ℕ)
    (μ : SourceCounters 0 K d → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hInit : ∀ x, μ x ≠ 0 → x.failures.val = 0)
    (J : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (q ω rC L s v δ : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hJ : ∀ i x a y, 0 ≤ J i x a y ∧ (J i x a y ≠ 0 → x.Lawful a y))
    (hJoint : ∀ i x a, ∑ y, J i x a y = counterAttemptRate q (w i x) (p i x) a)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hRates : ∀ i x, w i x ≤ ω ∧ p i x ≤ rC * (ω - w i x))
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : rC * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L) :
    ∑ x, runFiniteKernels μ (fun i x => eraseCounterAttempt (J i x)) N x *
        sourceAcceptedPayoff ω s (δ * N) x ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) := by
  let Kern (i : ℕ) (x : SourceCounters i K d) := eraseCounterAttempt (J i x)
  let T (i : ℕ) := runFiniteKernels μ Kern i
  let c := Real.exp (v ^ 2 / 8)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hProb := counterKernel_dist μ Kern hμ hμNorm
    (counterJoint_nonneg J fun i x a y => (hJ i x a y).1) (counterJoint_norm J q w p hJoint)
  have hTilt (i : ℕ) : ∑ x, T i x * tiltedWeight ω s v x ≤ c ^ i := by
    induction i with
    | zero =>
      rw [pow_zero, ← hμNorm]
      apply Finset.sum_le_sum
      intro x _
      change μ x * tiltedWeight ω s v x ≤ μ x
      by_cases hx : μ x = 0
      · simp [hx]
      · have hZero : x.deficit ω = 0 := by simp [SourceCounters.deficit]
        simp [tiltedWeight, hInit x hx, hZero]
    | succ i ih =>
      have hRow (x : SourceCounters i K d) :
          ∑ y, Kern i x y * tiltedWeight ω s v y ≤ tiltedWeight ω s v x * c :=
        tiltedCounter_row_le x (J i x) q (w i x) (p i x) ω rC L s v
          (fun a y => (hJ i x a y).2) (hJoint i x) hq hω (hRates i x).1 (hRates i x).2
          hs hv hvLog hCost hBalance
      calc
        _ = ∑ x, T i x * ∑ y, Kern i x y * tiltedWeight ω s v y := by
          simp only [T, runFiniteKernels, applyFiniteKernel, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [mul_assoc, ← Finset.mul_sum]
        _ ≤ ∑ x, T i x * (tiltedWeight ω s v x * c) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hRow x) ((hProb i).1 x)
        _ ≤ c ^ (i + 1) := by
          simp only [← mul_assoc, ← Finset.sum_mul, pow_succ]
          exact mul_le_mul_of_nonneg_right ih hc
  have hPayoff (x : SourceCounters N K d) :
      sourceAcceptedPayoff ω s (δ * N) x ≤ Real.exp (v * (δ * N)) * tiltedWeight ω s v x := by
    unfold sourceAcceptedPayoff tiltedWeight
    rw [← Real.exp_add]
    split
    · rename_i h
      apply Real.exp_le_exp.mpr
      have hScale := mul_le_mul_of_nonneg_left h.1 hv
      linarith only [hScale]
    · exact (Real.exp_pos _).le
  calc
    _ ≤ ∑ x, T N x * (Real.exp (v * (δ * N)) * tiltedWeight ω s v x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hPayoff x) ((hProb N).1 x)
    _ = Real.exp (v * (δ * N)) * ∑ x, T N x * tiltedWeight ω s v x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.exp (v * (δ * N)) * c ^ N :=
      mul_le_mul_of_nonneg_left (hTilt N) (Real.exp_pos _).le
    _ = _ := by
      rw [show c = Real.exp (v ^ 2 / 8) from rfl, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- Bounded real tests are Lipschitz in finite total variation with constant their range. -/
theorem finitePayoff_tv_le {S : Type*} [Fintype S] (μ ν f : S → ℝ) (M : ℝ)
    (hμ : ∑ x, μ x = 1) (hν : ∑ x, ν x = 1) (hf : ∀ x, f x ∈ Set.Icc 0 M) :
    |(∑ x, μ x * f x) - (∑ x, ν x * f x)| ≤ M * finiteTvDist μ ν := by
  let g (x : S) := μ x - ν x
  have hZero : ∑ x, g x = 0 := by simp [g, Finset.sum_sub_distrib, hμ, hν]
  have hShift : (∑ x, μ x * f x) - (∑ x, ν x * f x) = ∑ x, g x * (f x - M / 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hZero, zero_mul, sub_zero]
    simp only [g, sub_mul, Finset.sum_sub_distrib]
  rw [hShift]
  calc
    _ ≤ ∑ x, |g x * (f x - M / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |g x| * (M / 2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩
    _ = _ := by
      rw [← Finset.sum_mul]
      unfold finiteTvDist
      change (∑ x, |g x|) * (M / 2) = M * ((1 / 2 : ℝ) * (∑ x, |g x|))
      ring

/-- Weighted accepted moment of the original finite counter process. The hypotheses are the
approximate conditional drift and the counting budget from the source comparison lemma. -/
theorem sourceWeightedAcceptedMoment {K d : ℕ} (N R : ℕ)
    (μ : SourceCounters 0 K d → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hInit : ∀ x, μ x ≠ 0 → x.failures.val = 0)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (dest : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (q ω r C₀ ε γ L s v δ : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hw : ∀ i x, w i x ∈ Set.Icc 0 1) (hp : ∀ i x, p i x ∈ Set.Icc 0 1)
    (hDest : ∀ i x a y, 0 ≤ dest i x a y) (hDestNorm : ∀ i x a, ∑ y, dest i x a y = 1)
    (hLawful : ∀ i x a y,
      counterAttemptMass q (w i x) (p i x) (dest i x) a y ≠ 0 → x.Lawful a y)
    (hEvents : ∑ i ∈ Finset.range N, Fintype.card (SourceCounters i K d) ≤ R)
    (hApprox : ∀ i < N, ∀ x, γ ≤ runFiniteKernels μ (sourceCounterKernel q w p dest) i x →
      w i x ≤ ω + ε ∧ p i x ≤ r * C₀ * (ω - w i x) + r * ε)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * C₀ * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L) :
    ∑ x, runFiniteKernels μ (sourceCounterKernel q w p dest) N x *
        sourceAcceptedPayoff ω s (δ * N) x ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) + Real.exp (s * d) * (R * γ + 2 * N * ε) := by
  obtain ⟨J, w', p', hJ, hJoint, hRates, hTV⟩ :=
    sourceCounterComparison N R μ hμ hμNorm w p dest q ω r C₀ ε γ hq hω hr hC hε hγ hw hp hDest
      hDestNorm hLawful hEvents hApprox
  let original := sourceCounterKernel q w p dest
  let compared (i : ℕ) (x : SourceCounters i K d) := eraseCounterAttempt (J i x)
  let F := sourceAcceptedPayoff (K := K) (d := d) (i := N) ω s (δ * N)
  have hOrigJointPos (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt)
      (y : SourceCounters (i + 1) K d) :
      0 ≤ counterAttemptMass q (w i x) (p i x) (dest i x) a y := by
    unfold counterAttemptMass
    apply mul_nonneg _ (hDest i x a y)
    cases a with
    | keep => exact mul_nonneg hq.1 (sub_nonneg.mpr (hp i x).2)
    | keepFailure => exact mul_nonneg hq.1 (hp i x).1
    | testLoss => exact mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr (hw i x).2)
    | testWin => exact mul_nonneg (sub_nonneg.mpr hq.2) (hw i x).1
  have hOrigJoint (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) :
      ∑ y, counterAttemptMass q (w i x) (p i x) (dest i x) a y = counterAttemptRate q (w i x) (p i x) a := by
    simp only [counterAttemptMass, ← Finset.mul_sum, hDestNorm, mul_one]
  have hOrigNorm := (counterKernel_dist μ original hμ hμNorm (counterJoint_nonneg _ hOrigJointPos)
    (counterJoint_norm _ q w p hOrigJoint) N).2
  have hCompareNorm := (counterKernel_dist μ compared hμ hμNorm
    (counterJoint_nonneg J fun i x a y => (hJ i x a y).1) (counterJoint_norm J q w' p' hJoint) N).2
  have hExact := sourceMoment_finite_kernel N μ hμ hμNorm hInit J q ω (r * C₀) L s v δ w' p'
    hJ hJoint hq hω (fun i x => ⟨(hRates i x).1.2, (hRates i x).2.1.2⟩) hs hv hvLog hCost hBalance
  have hDiff := (finitePayoff_tv_le _ _ F (Real.exp (s * d)) hOrigNorm hCompareNorm
    (sourceAcceptedPayoff_bounds ω s (δ * N) hs)).trans
      (mul_le_mul_of_nonneg_left hTV (Real.exp_pos _).le)
  change |(∑ x, runFiniteKernels μ original N x * F x) -
    (∑ x, runFiniteKernels μ compared N x * F x)| ≤ _ at hDiff
  change (∑ x, runFiniteKernels μ compared N x * F x) ≤ _ at hExact
  change (∑ x, runFiniteKernels μ original N x * F x) ≤ _
  linarith only [(abs_le.mp hDiff).2, hExact]

/-- The numerical choices in the source protocol ensure that the tilt stays below
`log 2` and the exponent in the accepted-moment bound is at most `1.01 d`.
The coefficient budget can be any number at least one, including the paper's 63. -/
theorem sourceMoment_parameter_bounds (K d : ℕ) (hd : 1 ≤ d) (hdK : d ≤ K)
    (C₀ Ccoef : ℝ) (hC₀ : 1 ≤ C₀) (hCoeff : 1 ≤ Ccoef) :
    let β : ℝ := d / K
    let L := C₀ * (8192 * Ccoef ^ 2 / β - β / 2)
    let q := β / (4 * L ^ 2)
    let δ := β / (16 * L)
    let N := ⌈4 * (K : ℝ) / q⌉₊
    let v := 2 * q * L / (1 - q)
    0 < q ∧ q ≤ ((2 : ℝ) ^ 26)⁻¹ ∧
      0 ≤ v ∧ v ≤ ((2 : ℝ) ^ 12)⁻¹ ∧ v ≤ Real.log 2 ∧
      v * δ * N + N * v ^ 2 / 8 ≤ (101 / 100 : ℝ) * d := by
  let β : ℝ := d / K
  let L := C₀ * (8192 * Ccoef ^ 2 / β - β / 2)
  let q := β / (4 * L ^ 2)
  let δ := β / (16 * L)
  let N := ⌈4 * (K : ℝ) / q⌉₊
  let v := 2 * q * L / (1 - q)
  change 0 < q ∧ q ≤ ((2 : ℝ) ^ 26)⁻¹ ∧
    0 ≤ v ∧ v ≤ ((2 : ℝ) ^ 12)⁻¹ ∧ v ≤ Real.log 2 ∧
    v * δ * N + N * v ^ 2 / 8 ≤ (101 / 100 : ℝ) * d
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hd.trans hdK
  have hKPos : (0 : ℝ) < K := by linarith
  have hdPos : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hβ : 0 < β := div_pos hdPos hKPos
  have hβOne : β ≤ 1 := (div_le_one hKPos).mpr (by exact_mod_cast hdK)
  have hβK : β * K = d := div_mul_cancel₀ _ hKPos.ne'
  have hCoeffSq : (1 : ℝ) ≤ Ccoef ^ 2 := one_le_pow₀ hCoeff
  have hFraction : (8192 : ℝ) ≤ 8192 * Ccoef ^ 2 / β := (le_div_iff₀ hβ).mpr (by linarith)
  have hL : 4096 ≤ L := by
    have hInterior : (4096 : ℝ) ≤ 8192 * Ccoef ^ 2 / β - β / 2 := by linarith
    have hMult := mul_le_mul_of_nonneg_right hC₀ (show 0 ≤ 8192 * Ccoef ^ 2 / β - β / 2 by linarith)
    dsimp only [L]
    linarith
  have hLPos : 0 < L := by linarith
  have hLDen : 0 < 4 * L ^ 2 := by positivity
  have hq : 0 < q := div_pos hβ hLDen
  have hqBound : q ≤ ((2 : ℝ) ^ 26)⁻¹ := by
    apply (div_le_iff₀ hLDen).mpr
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4096) hL 2
    norm_num at hs ⊢
    linarith
  have hqSmall : q ≤ (1 / 1000 : ℝ) := hqBound.trans (by norm_num)
  have hqOne : q < 1 := by linarith
  have hOneSub : 0 < 1 - q := sub_pos.mpr hqOne
  have hQL : q * (4 * L ^ 2) = β := div_mul_cancel₀ _ hLDen.ne'
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hvEq : v = β / (2 * L * (1 - q)) := by
    have hNum : 2 * q * L = β / (2 * L) :=
      (eq_div_iff (by positivity : (2 : ℝ) * L ≠ 0)).mpr (by nlinarith only [hQL])
    dsimp only [v]
    rw [hNum, div_div]
  have hvBound : v ≤ ((2 : ℝ) ^ 12)⁻¹ := by
    rw [hvEq]
    apply (div_le_iff₀ (by positivity : 0 < 2 * L * (1 - q))).mpr
    have hDen : (4096 : ℝ) ≤ (2 * L) * (1 - q) := by
      calc
        _ = (2 * 4096) * (1 / 2 : ℝ) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
    norm_num
    linarith
  have hvLog : v ≤ Real.log 2 := by
    have hLog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at hLog
    norm_num at hLog hvBound
    linarith
  refine ⟨hq, hqBound, hv, hvBound, hvLog, ?_⟩
  have hCeil : (N : ℝ) ≤ 4 * K / q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hqN : q * N ≤ 4 * K + q := by
    calc
      _ ≤ q * (4 * K / q + 1) := mul_le_mul_of_nonneg_left hCeil hq.le
      _ = _ := by field_simp [hq.ne']
  let t := (1 - q)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr hOneSub.le
  have htBound : t ≤ (1002 / 1000 : ℝ) := by
    rw [show t = 1 / (1 - q) by simp [t, one_div]]
    apply (div_le_iff₀ hOneSub).mpr
    linarith
  have htSq := pow_le_pow_left₀ ht htBound 2
  let A := q * N * β / 8
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hABound : A ≤ (501 / 1000 : ℝ) * d := by
    have hqNK : q * N ≤ (4.008 : ℝ) * K := by linarith
    have hMul := mul_le_mul_of_nonneg_right hqNK hβ.le
    have hKB : (K : ℝ) * β = d := by rw [mul_comm, hβK]
    dsimp only [A]
    nlinarith only [hMul, hKB]
  have hvT : v = 2 * q * L * t := by rw [show v = 2 * q * L / (1 - q) from rfl, div_eq_mul_inv]
  have hδL : δ * L = β / 16 := by
    dsimp only [δ]
    field_simp [hLPos.ne']
  have hLinear : v * δ * N = A * t := by
    rw [hvT]
    calc
      _ = (q * N * 2 * t) * (δ * L) := by ring
      _ = _ := by rw [hδL]; dsimp only [A]; ring
  have hQuadratic : N * v ^ 2 / 8 = A * t ^ 2 := by
    rw [hvT]
    calc
      _ = (q * N / 8) * t ^ 2 * (q * (4 * L ^ 2)) := by ring
      _ = _ := by rw [hQL]; dsimp only [A]; ring
  rw [hLinear, hQuadratic, ← mul_add]
  calc
    _ ≤ ((501 / 1000 : ℝ) * d) * ((1002 / 1000 : ℝ) + (1002 / 1000 : ℝ) ^ 2) :=
      mul_le_mul hABound (add_le_add htBound htSq) (by positivity) (by positivity)
    _ ≤ _ := by linarith only [hdPos]

end QSampVerif
