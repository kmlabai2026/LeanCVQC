import Theorems.Lem_QSampVerif_WeightedSourceMoment

set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

private def sourceCounterTuple (n K d : ℕ) :
    SourceCounters n K d ≃ Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (K + 1) × Fin (d + 1) × Bool where
  toFun x := (x.tests, x.wins, x.keeps, x.marks, x.failures, x.aborted)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv := by rintro ⟨a, b, c, e, f, g⟩; rfl
  right_inv := by rintro ⟨a, b, c, e, f, g⟩; rfl

theorem card_sourceCounters (n K d : ℕ) :
    Fintype.card (SourceCounters n K d) = 2 * (n + 1)^3 * (K + 1) * (d + 1) := by
  rw [Fintype.card_congr (sourceCounterTuple n K d)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The common-event simulation needs at most the paper's budget of
time–counter events, including the possible absorbing abort bit. -/
theorem sourceCounterEvents_le (N K d : ℕ) (hK : K ≤ N) (hd : d ≤ N) :
    ∑ i ∈ Finset.range N, Fintype.card (SourceCounters i K d) ≤ 2 * (N + 1)^7 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range N, 2 * (N + 1)^3 * (N + 1) * (N + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [card_sourceCounters]
      have hiN := (Finset.mem_range.mp hi).le
      gcongr
    _ = N * (2 * (N + 1)^3 * (N + 1) * (N + 1)) := by simp
    _ ≤ (N + 1) * (2 * (N + 1)^3 * (N + 1) * (N + 1)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = 2 * (N + 1)^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))

private def recordedCounterFallback {i K d : ℕ} (x : SourceCounters i K d)
    (a : SourceAttempt) : SourceCounters (i + 1) K d :=
  match a with
  | .keep => ⟨x.tests.castSucc, x.wins.castSucc, x.keeps.succ, x.marks, x.failures, x.aborted⟩
  | _ => ⟨x.tests.succ, x.wins.castSucc, x.keeps.castSucc, x.marks, x.failures, x.aborted⟩

/-- A transition recorder keeps the old counter, attempt tag and new counter.
The normalized law at a given attempt divides by that tag's own mass. -/
noncomputable def recordedCounterDest {K d : ℕ}
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) (y : SourceCounters (i + 1) K d) : ℝ :=
  let z := ∑ u, joint i x a u
  if z = 0 then if y = recordedCounterFallback x a then 1 else 0 else joint i x a y / z

theorem recordedCounterDest_nonneg {K d : ℕ}
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (h : ∀ i x a y, 0 ≤ joint i x a y) (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt)
    (y : SourceCounters (i + 1) K d) : 0 ≤ recordedCounterDest joint i x a y := by
  unfold recordedCounterDest
  dsimp only
  split
  · split <;> positivity
  · exact div_nonneg (h i x a y) (Finset.sum_nonneg fun z _ => h i x a z)

theorem recordedCounterDest_sum {K d : ℕ}
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) :
    ∑ y, recordedCounterDest joint i x a y = 1 := by
  by_cases h : ∑ y, joint i x a y = 0
  · simp [recordedCounterDest, h]
  · simp only [recordedCounterDest, if_neg h, ← Finset.sum_div, div_self h]

private theorem recordedCounterDest_mul {K d : ℕ}
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (h : ∀ i x a y, 0 ≤ joint i x a y) (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt)
    (y : SourceCounters (i + 1) K d) :
    (∑ u, joint i x a u) * recordedCounterDest joint i x a y = joint i x a y := by
  let z := ∑ u, joint i x a u
  change z * (if z = 0 then if y = recordedCounterFallback x a then 1 else 0 else joint i x a y / z) = _
  by_cases hz : z = 0
  · have hy : joint i x a y ≤ z := Finset.single_le_sum (fun u _ => h i x a u) (Finset.mem_univ y)
    rw [hz, zero_mul]
    exact le_antisymm (h i x a y) (hz ▸ hy)
  · rw [if_neg hz, mul_div_cancel₀ _ hz]

private theorem counterAttemptMass_recorded {K d : ℕ}
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hPos : ∀ i x a y, 0 ≤ joint i x a y)
    (q : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hRate : ∀ i x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) (y : SourceCounters (i + 1) K d) :
    mass i x * counterAttemptMass q (w i x) (p i x) (recordedCounterDest joint i x) a y =
      joint i x a y := by
  rw [counterAttemptMass, ← mul_assoc, ← hRate]
  exact recordedCounterDest_mul joint hPos i x a y

/-- Markovizing the actual joint probability recorder preserves every one-time
counter marginal. The premise for attempt tags is the literal conditional rate
identity, which is still meaningful on counter events of probability zero. -/
theorem sourceCounterMarginals_of_recorded {K d : ℕ}
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hPos : ∀ i x a y, 0 ≤ joint i x a y)
    (hNext : ∀ i y, mass (i + 1) y = ∑ x, eraseCounterAttempt (joint i x) y)
    (q : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hRate : ∀ i x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (i : ℕ) :
    runFiniteKernels (mass 0) (sourceCounterKernel q w p (recordedCounterDest joint)) i = mass i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext y
    rw [hNext]
    change (∑ x, runFiniteKernels (mass 0) (sourceCounterKernel q w p (recordedCounterDest joint)) i x *
      sourceCounterKernel q w p (recordedCounterDest joint) i x y) = _
    simp only [ih]
    apply Finset.sum_congr rfl
    intro x _
    simp only [sourceCounterKernel, eraseCounterAttempt, mul_add,
      counterAttemptMass_recorded mass joint hPos q w p hRate]

private theorem recordedCounterDest_lawful {K d : ℕ}
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hPos : ∀ i x a y, 0 ≤ joint i x a y)
    (hLegal : ∀ i x a y, joint i x a y ≠ 0 → x.Lawful a y)
    (q : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hRate : ∀ i x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : ∀ i x, mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) (y : SourceCounters (i + 1) K d)
    (h : counterAttemptMass q (w i x) (p i x) (recordedCounterDest joint i x) a y ≠ 0) : x.Lawful a y := by
  by_cases hx : mass i x = 0
  · obtain ⟨hW, hP⟩ := hZero i x hx
    have hSum : ∑ u, joint i x a u = 0 := by rw [hRate, hx, zero_mul]
    have hy : y = recordedCounterFallback x a := by
      by_contra hne
      exact h (by simp [counterAttemptMass, recordedCounterDest, hSum, hne])
    subst y
    cases a
    · exact ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩
    · exact (h (by simp [counterAttemptMass, counterAttemptRate, hP])).elim
    · exact ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩
    · exact (h (by simp [counterAttemptMass, counterAttemptRate, hW])).elim
  · apply hLegal i x a y
    rw [← counterAttemptMass_recorded mass joint hPos q w p hRate]
    exact mul_ne_zero hx h

/-- The weighted accepted moment applies directly to normalized recorded
experiments, with an explicit bound on the number of common-event tests. -/
theorem recordedSourceWeightedAcceptedMoment {K d : ℕ} (N : ℕ) (hK : K ≤ N) (hd : d ≤ N)
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hPos : ∀ i x a y, 0 ≤ joint i x a y)
    (hLegal : ∀ i x a y, joint i x a y ≠ 0 → x.Lawful a y)
    (hμ : ∀ x, 0 ≤ mass 0 x) (hμNorm : ∑ x, mass 0 x = 1)
    (hInit : ∀ x, mass 0 x ≠ 0 → x.failures.val = 0)
    (hNext : ∀ i y, mass (i + 1) y = ∑ x, eraseCounterAttempt (joint i x) y)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (q ω r C₀ ε γ L s v δ : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hw : ∀ i x, w i x ∈ Set.Icc 0 1) (hp : ∀ i x, p i x ∈ Set.Icc 0 1)
    (hRate : ∀ i x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : ∀ i x, mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (hApprox : ∀ i < N, ∀ x, γ ≤ mass i x → w i x ≤ ω + ε ∧ p i x ≤ r * C₀ * (ω - w i x) + r * ε)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * C₀ * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L) :
    ∑ x, mass N x * sourceAcceptedPayoff ω s (δ * N) x ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) + Real.exp (s * d) * (((2 * (N + 1)^7 : ℕ) : ℝ) * γ + 2 * N * ε) := by
  have hEx := sourceCounterMarginals_of_recorded mass joint hPos hNext q w p hRate
  rw [← hEx N]
  apply sourceWeightedAcceptedMoment N (2 * (N + 1)^7) (mass 0) hμ hμNorm hInit w p
    (recordedCounterDest joint) q ω r C₀ ε γ L s v δ hq hω hr hC hε hγ hw hp
    (recordedCounterDest_nonneg joint hPos) (recordedCounterDest_sum joint)
    (recordedCounterDest_lawful mass joint hPos hLegal q w p hRate hZero)
    (sourceCounterEvents_le N K d hK hd) _ hs hv hvLog hCost hBalance
  intro i hi x hx
  exact hApprox i hi x (by simpa only [hEx i] using hx)

end QSampVerif
