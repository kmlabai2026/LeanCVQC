import Theorems.Lem_QSampVerif_RSPNativeMarkedAcceptance
import Theorems.Lem_QSampVerif_FiniteMarkedCounterMoment

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

/-- The state and protected count readouts of every actual coherent prefix.
Successive prefixes may use the same arena and all earlier record banks. -/
structure NativeMarkedCounterTrajectory (m K d : ℕ) where
  state : ℕ → QState m
  counts : (i : ℕ) → Qubits m → SourceCounters i K d
  prior : (i : ℕ) → Qubits m → SourceCounters i K d
  attempt : ℕ → Qubits m → SourceAttempt

namespace NativeMarkedCounterTrajectory

private noncomputable def allAttempts : Finset SourceAttempt := {.keep, .keepFailure, .testLoss, .testWin}

noncomputable local instance : Fintype SourceAttempt where
  elems := allAttempts
  complete := by intro a; cases a <;> simp [allAttempts]

noncomputable def mass {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) : ℝ :=
  ∑ x : Qubits m, if X.counts i x = c then ‖X.state i x‖ ^ 2 else 0

noncomputable def joint {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (a : SourceAttempt) (next : SourceCounters (i+1) K d) : ℝ :=
  ∑ x : Qubits m, if X.prior i x = c ∧ X.attempt i x = a ∧ X.counts (i+1) x = next then
    ‖X.state (i+1) x‖ ^ 2 else 0

theorem mass_nonneg {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d) :
    0 ≤ X.mass i c := Finset.sum_nonneg fun x _ => by split <;> positivity

theorem joint_nonneg {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d)
    (a : SourceAttempt) (next : SourceCounters (i+1) K d) :
    0 ≤ X.joint i c a next := Finset.sum_nonneg fun x _ => by split <;> positivity

theorem joint_lawful {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (hLegal : ∀ x, X.state (i+1) x ≠ 0 → (X.prior i x).Lawful (X.attempt i x) (X.counts (i+1) x))
    (c : SourceCounters i K d) (a : SourceAttempt) (next : SourceCounters (i+1) K d)
    (h : X.joint i c a next ≠ 0) : c.Lawful a next := by
  by_contra hBad
  apply h
  unfold joint
  apply Finset.sum_eq_zero
  intro x _
  split
  · rename_i hEvent
    have hZero : X.state (i+1) x = 0 := by
      by_contra hn
      have hl := hLegal x hn
      rw [hEvent.1, hEvent.2.1, hEvent.2.2] at hl
      exact hBad hl
    simp only [hZero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · rfl

private theorem eraseCounterAttempt_as_sum {S : Type*} (m : SourceAttempt → S → ℝ) (y : S) :
    eraseCounterAttempt m y = ∑ a, m a y := by
  have hEnum : Finset.univ = allAttempts := rfl
  rw [hEnum]
  simp [allAttempts, eraseCounterAttempt, Finset.sum_insert, add_assoc]

theorem mass_succ {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (next : SourceCounters (i+1) K d) : X.mass (i+1) next = ∑ c, eraseCounterAttempt (X.joint i c) next := by
  symm
  let term (p : SourceCounters i K d × SourceAttempt) (x : Qubits m) :=
    if X.prior i x = p.1 ∧ X.attempt i x = p.2 ∧ X.counts (i+1) x = next then ‖X.state (i+1) x‖ ^ 2 else 0
  have hCombine : (∑ c, eraseCounterAttempt (X.joint i c) next) = ∑ p, ∑ x, term p x := by
    rw [Fintype.sum_prod_type]
    simp only [eraseCounterAttempt_as_sum, joint, term]
  rw [hCombine, Finset.sum_comm, mass]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [term]
  let seen := (X.prior i x, X.attempt i x)
  by_cases h : X.counts (i+1) x = next
  · simp only [h, and_true, if_true]
    rw [Finset.sum_eq_single seen]
    · simp [seen]
    · intro j _ hj
      apply if_neg
      rintro ⟨h₀, h₁⟩
      exact hj (Prod.ext h₀.symm h₁.symm)
    · simp
  · simp [h]

theorem mass_weighted {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ)
    (payoff : SourceCounters i K d → ℝ) :
    (∑ c, X.mass i c * payoff c) = ∑ x : Qubits m, ‖X.state i x‖ ^ 2 * payoff (X.counts i x) := by
  simp only [mass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (X.counts i x)]
  · simp only [if_true]
  · intro c _ hc
    exact if_neg hc.symm
  · simp

theorem mass_sum {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) :
    (∑ c, X.mass i c) = bornWeight (X.state i) := by
  simpa only [bornWeight, mul_one] using X.mass_weighted i (fun _ => 1)

theorem initial_failure {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (hInit : ∀ x, X.state 0 x ≠ 0 → (X.counts 0 x).failures.val = 0)
    (c : SourceCounters 0 K d) (hc : X.mass 0 c ≠ 0) : c.failures.val = 0 := by
  by_contra hBad
  apply hc
  unfold mass
  apply Finset.sum_eq_zero
  intro x _
  split
  · rename_i h
    have hZero : X.state 0 x = 0 := by
      by_contra hn
      exact hBad (h ▸ hInit x hn)
    simp [hZero]
  · rfl

end NativeMarkedCounterTrajectory

/-- The native accepted exponential payoff is bounded by the weighted
moment of its exact physical counters. Shortage contributes zero to the
native accepted observable. -/
theorem nativeMarkedAcceptedPayoff_le_counter {m K d i : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (C₀ : ℕ) (s : ℝ) (hCal : 0 < rspCalibrationNumerator C₀ K d) :
    (∑ x : Qubits m, if rspMarkedAccepted C₀ K d (X.counts i x).keeps.val (X.counts i x).tests.val
      (X.counts i x).wins.val (X.counts i x).aborted then
      ‖X.state i x‖ ^ 2 * Real.exp (s * (X.counts i x).failures.val) else 0) ≤
      ∑ c, X.mass i c * sourceAcceptedPayoff ((22 + Real.sqrt 2) / 24) s
        (rspScoreTolerance C₀ K d * rspAttemptCount C₀ K d) c := by
  rw [X.mass_weighted]
  apply Finset.sum_le_sum
  intro x _
  let c := X.counts i x
  by_cases h : rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted = true
  · have hParts := h
    simp only [rspMarkedAccepted, Bool.and_eq_true] at hParts
    obtain ⟨⟨hAbort, _⟩, hScore⟩ := hParts
    have ha : c.aborted = false := by cases hx : c.aborted <;> simp_all
    have hScore' := (rspScoreAccepted_iff C₀ K d c.tests.val c.wins.val hCal).mp hScore
    change (if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then _ else _) ≤ _
    rw [if_pos h, sourceAcceptedPayoff, if_pos ⟨hScore', ha⟩]
  · change (if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then _ else _) ≤ _
    rw [if_neg h]
    apply mul_nonneg (sq_nonneg _)
    unfold sourceAcceptedPayoff
    split <;> positivity

/-- The weighted accepted comparison for a coherently compiled source run.
The counter marginals in the moment estimate are the actual Born law of its
protected records, including every clipped first and second reply. -/
theorem nativeMarkedWeightedAcceptedMoment {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (C₀ : ℕ) (hCal : 0 < rspCalibrationNumerator C₀ K d)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (q r drift slack gamma L s v : ℝ) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hDrift : 0 ≤ drift) (hSlack : 0 ≤ slack) (hGamma : 0 ≤ gamma)
    (hNorm : bornWeight (X.state 0) = 1)
    (hInit : ∀ x, X.state 0 x ≠ 0 → (X.counts 0 x).failures.val = 0)
    (hLegal : ∀ i < rspAttemptCount C₀ K d, ∀ x, X.state (i+1) x ≠ 0 →
      (X.prior i x).Lawful (X.attempt i x) (X.counts (i+1) x))
    (hw : ∀ i < rspAttemptCount C₀ K d, ∀ x, w i x ∈ Set.Icc 0 1)
    (hp : ∀ i < rspAttemptCount C₀ K d, ∀ x, p i x ∈ Set.Icc 0 1)
    (hRate : ∀ i < rspAttemptCount C₀ K d, ∀ x a,
      (∑ y, X.joint i x a y) = X.mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : ∀ i < rspAttemptCount C₀ K d, ∀ x, X.mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * drift * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L)
    (hK : K ≤ rspAttemptCount C₀ K d) (hd : d ≤ rspAttemptCount C₀ K d)
    (hApprox : ∀ i < rspAttemptCount C₀ K d, ∀ x, gamma ≤ X.mass i x →
      w i x ≤ (22 + Real.sqrt 2) / 24 + slack ∧
        p i x ≤ r * drift * ((22 + Real.sqrt 2) / 24 - w i x) + r * slack) :
    let N := rspAttemptCount C₀ K d
    let δ := rspScoreTolerance C₀ K d
    (∑ x : Qubits m, if rspMarkedAccepted C₀ K d (X.counts N x).keeps.val (X.counts N x).tests.val
        (X.counts N x).wins.val (X.counts N x).aborted then
      ‖X.state N x‖ ^ 2 * Real.exp (s * (X.counts N x).failures.val) else 0) ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) +
        Real.exp (s * d) * (((2 * (N + 1)^7 : ℕ) : ℝ) * gamma + 2 * N * slack) := by
  let N := rspAttemptCount C₀ K d
  let δ := rspScoreTolerance C₀ K d
  let ω := (22 + Real.sqrt 2) / 24
  have hω : ω ∈ Set.Icc 0 1 := by
    constructor
    · change 0 ≤ ω
      unfold ω
      positivity
    · change ω ≤ 1
      unfold ω
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hBound := recordedSourceWeightedAcceptedMoment_finite N hK hd X.mass X.joint
    (fun i _ => X.mass_nonneg i) ((X.mass_sum 0).trans hNorm) (X.initial_failure hInit)
    (fun i _ => X.joint_nonneg i) (fun i hi => X.joint_lawful i (hLegal i hi)) (fun i _ => X.mass_succ i)
    w p q ω r drift slack gamma L s v δ hq hω hr hDrift hSlack hGamma hw hp hRate hZero hApprox hs hv hvLog hCost hBalance
  exact (nativeMarkedAcceptedPayoff_le_counter (i := N) X C₀ s hCal).trans hBound

end QSampVerif.HNTest
