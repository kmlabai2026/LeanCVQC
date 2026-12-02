import Theorems.Lem_QSampVerif_SimulationError
import Theorems.Lem_QSampVerif_SourceMoment

set_option autoImplicit false

namespace QSampVerif

/-- The exact comparison removes the portion of the win rate above the optimal score. -/
def clippedWin (ω w : ℝ) : ℝ := min w ω

/-- The exact comparison removes up to the failure slack from the failure rate. -/
def clippedFailure (r ε p : ℝ) : ℝ := max (p - r * ε) 0

theorem counter_clip_rates (ω w p r C₀ ε : ℝ)
    (hω : ω ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε)
    (hApproxWin : w ≤ ω + ε) (hApproxFailure : p ≤ r * C₀ * (ω - w) + r * ε) :
    (clippedWin ω w ∈ Set.Icc 0 ω ∧ 0 ≤ w - clippedWin ω w ∧ w - clippedWin ω w ≤ ε) ∧
      (clippedFailure r ε p ∈ Set.Icc 0 (r * C₀ * (ω - clippedWin ω w)) ∧
        0 ≤ p - clippedFailure r ε p ∧ p - clippedFailure r ε p ≤ r * ε) := by
  have hWin : clippedWin ω w ≤ w := min_le_left _ _
  have hScore : clippedWin ω w ≤ ω := min_le_right _ _
  have hSlack : 0 ≤ r * ε := mul_nonneg hr.1 hε
  have hProd : 0 ≤ r * C₀ := mul_nonneg hr.1 hC
  refine ⟨⟨⟨le_min hw.1 hω.1, hScore⟩, sub_nonneg.mpr hWin, ?_⟩, ?_⟩
  · unfold clippedWin
    rcases le_total w ω with hwω | hωw
    · rw [min_eq_left hwω, sub_self]
      exact hε
    · rw [min_eq_right hωw]
      linarith
  refine ⟨⟨le_max_right _ _, ?_⟩, ?_, ?_⟩
  · unfold clippedFailure
    apply max_le
    · calc
        p - r * ε ≤ r * C₀ * (ω - w) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hWin ω) hProd
    · exact mul_nonneg hProd (sub_nonneg.mpr hScore)
  · unfold clippedFailure
    exact sub_nonneg.mpr (max_le (sub_le_self _ hSlack) hp.1)
  · have h := le_max_left (p - r * ε) 0
    unfold clippedFailure
    linarith

private noncomputable def pushCounterMass {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → S) (mass : S → ℝ) (y : S) : ℝ :=
  ∑ x, if f x = y then mass x else 0

private lemma pushCounterMass_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → S) {mass : S → ℝ} (h : ∀ x, 0 ≤ mass x) (y : S) :
    0 ≤ pushCounterMass f mass y :=
  Finset.sum_nonneg fun x _ => by split <;> simp [h x]

private lemma sum_pushCounterMass {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → S) (mass : S → ℝ) : ∑ y, pushCounterMass f mass y = ∑ x, mass x := by
  unfold pushCounterMass
  rw [Finset.sum_comm]
  simp

/-- Four tagged probability masses yield a counter transition after erasing the attempt tag. -/
def eraseCounterAttempt {S : Type*} (m : SourceAttempt → S → ℝ) (y : S) : ℝ :=
  m .keep y + m .keepFailure y + m .testLoss y + m .testWin y

/-- Joint probabilities of test/keep and conditional win/failure. -/
def counterAttemptRate (q w p : ℝ) : SourceAttempt → ℝ
  | .keep => q * (1 - p)
  | .keepFailure => q * p
  | .testLoss => (1 - q) * (1 - w)
  | .testWin => (1 - q) * w

/-- Convert a conditional destination law into the joint transition law. -/
def counterAttemptMass {S : Type*} (q w p : ℝ) (dest : SourceAttempt → S → ℝ)
    (a : SourceAttempt) (y : S) : ℝ :=
  counterAttemptRate q w p a * dest a y

/-- Move the removed failure and win mass to their corresponding quiet-keep and
test-loss destinations. Only the indicated outcome is changed. -/
noncomputable def clipCounterAttemptMass {S : Type*} [Fintype S] [DecidableEq S]
    (q w p w' p' : ℝ) (dest : SourceAttempt → S → ℝ) (noFailure noWin : S → S) :
    SourceAttempt → S → ℝ
  | .keep => fun y => q * (1 - p) * dest .keep y +
      q * (p - p') * pushCounterMass noFailure (dest .keepFailure) y
  | .keepFailure => fun y => q * p' * dest .keepFailure y
  | .testLoss => fun y => (1 - q) * (1 - w) * dest .testLoss y +
      (1 - q) * (w - w') * pushCounterMass noWin (dest .testWin) y
  | .testWin => fun y => (1 - q) * w' * dest .testWin y

private lemma counterAttemptMass_nonneg {S : Type*} (q w p : ℝ)
    (dest : SourceAttempt → S → ℝ) (hDest : ∀ a y, 0 ≤ dest a y)
    (hq : q ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1) (a : SourceAttempt) (y : S) :
    0 ≤ counterAttemptMass q w p dest a y := by
  cases a <;> simp only [counterAttemptMass, counterAttemptRate] <;>
    apply mul_nonneg _ (hDest _ y) <;>
    exact mul_nonneg (by first | exact hq.1 | exact sub_nonneg.mpr hq.2)
      (by first | exact hw.1 | exact hp.1 | exact sub_nonneg.mpr hw.2 | exact sub_nonneg.mpr hp.2)

private lemma clipCounterAttemptMass_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (q w p w' p' : ℝ) (dest : SourceAttempt → S → ℝ) (noFailure noWin : S → S)
    (hDest : ∀ a y, 0 ≤ dest a y) (hq : q ∈ Set.Icc 0 1)
    (hw : w ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1)
    (hw' : w' ∈ Set.Icc 0 w) (hp' : p' ∈ Set.Icc 0 p) (a : SourceAttempt) (y : S) :
    0 ≤ clipCounterAttemptMass q w p w' p' dest noFailure noWin a y := by
  have hQ : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  cases a with
  | keep =>
    exact add_nonneg (mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hp.2)) (hDest _ y))
      (mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hp'.2))
        (pushCounterMass_nonneg _ (hDest .keepFailure) y))
  | keepFailure => exact mul_nonneg (mul_nonneg hq.1 hp'.1) (hDest _ y)
  | testLoss =>
    exact add_nonneg (mul_nonneg (mul_nonneg hQ (sub_nonneg.mpr hw.2)) (hDest _ y))
      (mul_nonneg (mul_nonneg hQ (sub_nonneg.mpr hw'.2))
        (pushCounterMass_nonneg _ (hDest .testWin) y))
  | testWin => exact mul_nonneg (mul_nonneg hQ hw'.1) (hDest _ y)

private lemma sum_counterAttemptMass {S : Type*} [Fintype S] (q w p : ℝ)
    (dest : SourceAttempt → S → ℝ) (hNorm : ∀ a, ∑ y, dest a y = 1) (a : SourceAttempt) :
    ∑ y, counterAttemptMass q w p dest a y = counterAttemptRate q w p a := by
  simp only [counterAttemptMass, ← Finset.mul_sum, hNorm, mul_one]

private lemma sum_clipCounterAttemptMass {S : Type*} [Fintype S] [DecidableEq S]
    (q w p w' p' : ℝ) (dest : SourceAttempt → S → ℝ) (noFailure noWin : S → S)
    (hNorm : ∀ a, ∑ y, dest a y = 1) (a : SourceAttempt) :
    (∑ y, clipCounterAttemptMass q w p w' p' dest noFailure noWin a y) =
      counterAttemptRate q w' p' a := by
  cases a <;>
    simp only [clipCounterAttemptMass, counterAttemptRate, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_pushCounterMass, hNorm] <;> ring

private lemma eraseCounterAttempt_nonneg {S : Type*} {m : SourceAttempt → S → ℝ}
    (h : ∀ a y, 0 ≤ m a y) (y : S) : 0 ≤ eraseCounterAttempt m y := by
  unfold eraseCounterAttempt
  exact add_nonneg (add_nonneg (add_nonneg (h _ _) (h _ _)) (h _ _)) (h _ _)

private lemma eraseCounterAttempt_norm {S : Type*} [Fintype S] {m : SourceAttempt → S → ℝ}
    (q w p : ℝ) (h : ∀ a, ∑ y, m a y = counterAttemptRate q w p a) :
    ∑ y, eraseCounterAttempt m y = 1 := by
  simp only [eraseCounterAttempt, Finset.sum_add_distrib, h, counterAttemptRate]
  ring

/-- Changing the two rates costs at most the total moved mass. -/
theorem counter_clip_row_tv_le {S : Type*} [Fintype S] [DecidableEq S]
    (q w p w' p' : ℝ) (dest : SourceAttempt → S → ℝ) (noFailure noWin : S → S)
    (hDest : ∀ a y, 0 ≤ dest a y) (hNorm : ∀ a, ∑ y, dest a y = 1)
    (hq : q ∈ Set.Icc 0 1) (hw' : w' ≤ w) (hp' : p' ≤ p) :
    finiteTvDist (eraseCounterAttempt (counterAttemptMass q w p dest))
      (eraseCounterAttempt (clipCounterAttemptMass q w p w' p' dest noFailure noWin)) ≤
      q * (p - p') + (1 - q) * (w - w') := by
  let a := q * (p - p')
  let b := (1 - q) * (w - w')
  let P₀ := dest .keepFailure
  let P₁ := pushCounterMass noFailure P₀
  let W₀ := dest .testWin
  let W₁ := pushCounterMass noWin W₀
  have ha : 0 ≤ a := mul_nonneg hq.1 (sub_nonneg.mpr hp')
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hw')
  have hDiff (y : S) : eraseCounterAttempt (counterAttemptMass q w p dest) y -
      eraseCounterAttempt (clipCounterAttemptMass q w p w' p' dest noFailure noWin) y =
      a * (P₀ y - P₁ y) + b * (W₀ y - W₁ y) := by
    simp only [eraseCounterAttempt, counterAttemptMass, counterAttemptRate, clipCounterAttemptMass, a, b,
      P₀, P₁, W₀, W₁]
    ring
  have absDiff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |x - y| ≤ x + y :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  unfold finiteTvDist
  calc
    _ ≤ (1 / 2 : ℝ) * (∑ y, (a * (P₀ y + P₁ y) + b * (W₀ y + W₁ y))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro y _
      rw [hDiff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (absDiff (hDest .keepFailure y) (pushCounterMass_nonneg _ (hDest .keepFailure) y)) ha)
        (mul_le_mul_of_nonneg_left
          (absDiff (hDest .testWin y) (pushCounterMass_nonneg _ (hDest .testWin) y)) hb)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, P₀, P₁, W₀, W₁, sum_pushCounterMass, hNorm, a, b]
      ring

/-- Counter values after a given number of attempts. The cap on counted failures is
built into the state space, and the mark bound allows final dummy completion. -/
structure SourceCounters (n K d : ℕ) where
  tests : Fin (n + 1)
  wins : Fin (n + 1)
  keeps : Fin (n + 1)
  marks : Fin (K + 1)
  failures : Fin (d + 1)
  aborted : Bool
  deriving DecidableEq, Fintype

namespace SourceCounters

variable {n K d : ℕ}

/-- The four counters relevant to the moment bound follow their indicated increments.
Marks cannot decrease and the abort bit is absorbing. -/
def Lawful (x : SourceCounters n K d) (a : SourceAttempt) (y : SourceCounters (n + 1) K d) : Prop :=
  y.tests.val = x.tests.val + (match a with | .testLoss | .testWin => 1 | _ => 0) ∧
    y.wins.val = x.wins.val + (match a with | .testWin => 1 | _ => 0) ∧
    y.keeps.val = x.keeps.val + (match a with | .keep | .keepFailure => 1 | _ => 0) ∧
    y.failures.val = x.failures.val + (match a with | .keepFailure => 1 | _ => 0) ∧
    x.marks ≤ y.marks ∧ (x.aborted = true → y.aborted = true)

private def removeWin (y : SourceCounters n K d) : SourceCounters n K d :=
  { y with wins := ⟨y.wins.val - 1, (Nat.sub_le _ _).trans_lt y.wins.isLt⟩ }

private def removeFailure (y : SourceCounters n K d) : SourceCounters n K d :=
  { y with failures := ⟨y.failures.val - 1, (Nat.sub_le _ _).trans_lt y.failures.isLt⟩ }

private theorem lawful_removeWin {x : SourceCounters n K d} {y : SourceCounters (n + 1) K d}
    (h : x.Lawful .testWin y) : x.Lawful .testLoss y.removeWin := by
  obtain ⟨hTests, hWins, hKeeps, hFailures, hMarks, hAbort⟩ := h
  refine ⟨hTests, ?_, hKeeps, hFailures, hMarks, hAbort⟩
  change y.wins.val - 1 = x.wins.val + 0
  change y.wins.val = x.wins.val + 1 at hWins
  omega

private theorem lawful_removeFailure {x : SourceCounters n K d} {y : SourceCounters (n + 1) K d}
    (h : x.Lawful .keepFailure y) : x.Lawful .keep y.removeFailure := by
  obtain ⟨hTests, hWins, hKeeps, hFailures, hMarks, hAbort⟩ := h
  refine ⟨hTests, hWins, hKeeps, ?_, hMarks, hAbort⟩
  change y.failures.val - 1 = x.failures.val + 0
  change y.failures.val = x.failures.val + 1 at hFailures
  omega

private def quietKeep (x : SourceCounters n K d) : SourceCounters (n + 1) K d :=
  ⟨x.tests.castSucc, x.wins.castSucc, x.keeps.succ, x.marks, x.failures, x.aborted⟩

private def quietTestLoss (x : SourceCounters n K d) : SourceCounters (n + 1) K d :=
  ⟨x.tests.succ, x.wins.castSucc, x.keeps.castSucc, x.marks, x.failures, x.aborted⟩

private theorem lawful_quietKeep (x : SourceCounters n K d) : x.Lawful .keep x.quietKeep :=
  ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩

private theorem lawful_quietTestLoss (x : SourceCounters n K d) : x.Lawful .testLoss x.quietTestLoss :=
  ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩

private def rareAttemptMass (q : ℝ) (x : SourceCounters n K d) :
    SourceAttempt → SourceCounters (n + 1) K d → ℝ
  | .keep => fun y => if y = x.quietKeep then q else 0
  | .testLoss => fun y => if y = x.quietTestLoss then 1 - q else 0
  | _ => fun _ => 0

private lemma rareAttemptMass_nonneg {q : ℝ} (hq : q ∈ Set.Icc 0 1) (x : SourceCounters n K d)
    (a : SourceAttempt) (y : SourceCounters (n + 1) K d) : 0 ≤ x.rareAttemptMass q a y := by
  cases a <;> simp only [rareAttemptMass] <;> (try split) <;>
    first | exact hq.1 | exact sub_nonneg.mpr hq.2 | exact le_rfl

private lemma sum_rareAttemptMass (q : ℝ) (x : SourceCounters n K d) (a : SourceAttempt) :
    ∑ y, x.rareAttemptMass q a y = counterAttemptRate q 0 0 a := by
  cases a <;> simp [rareAttemptMass, counterAttemptRate]

private lemma rareAttemptMass_lawful (q : ℝ) (x : SourceCounters n K d) (a : SourceAttempt)
    (y : SourceCounters (n + 1) K d) (h : x.rareAttemptMass q a y ≠ 0) : x.Lawful a y := by
  cases a with
  | keep =>
    have hy : y = x.quietKeep := by
      by_contra hy
      exact h (if_neg hy)
    exact hy ▸ x.lawful_quietKeep
  | testLoss =>
    have hy : y = x.quietTestLoss := by
      by_contra hy
      exact h (if_neg hy)
    exact hy ▸ x.lawful_quietTestLoss
  | keepFailure => exact (h rfl).elim
  | testWin => exact (h rfl).elim

/-- A nonzero pushed mass comes from some nonzero original mass with that destination. -/
private lemma pushCounterMass_ne_zero {S : Type*} [Fintype S] [DecidableEq S]
    {f : S → S} {mass : S → ℝ} {y : S} (h : pushCounterMass f mass y ≠ 0) :
    ∃ x, f x = y ∧ mass x ≠ 0 := by
  classical
  by_contra hNone
  apply h
  apply Finset.sum_eq_zero
  intro x _
  split_ifs with hx
  · by_contra hx'
    exact hNone ⟨x, hx, hx'⟩
  · rfl

private lemma mul_ne_zero_of_scaled_ne_zero {a p p' m : ℝ} (hp' : 0 ≤ p' ∧ p' ≤ p)
    (h : a * p' * m ≠ 0) : a * p * m ≠ 0 := by
  have hpPos : 0 < p := (lt_of_le_of_ne hp'.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h)).symm).trans_le hp'.2
  exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h)) hpPos.ne')
    (right_ne_zero_of_mul h)

private lemma mul_ne_zero_of_removed_ne_zero {a p p' m₀ m : ℝ} (hp' : 0 ≤ p' ∧ p' ≤ p)
    (h : a * (p - p') * m₀ ≠ 0) (hm : m ≠ 0) : a * p * m ≠ 0 := by
  have hSub : p - p' ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hp : 0 < p := by
    have hPos : 0 < p - p' := lt_of_le_of_ne (sub_nonneg.mpr hp'.2) hSub.symm
    linarith [hp'.1]
  exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h)) hp.ne') hm

private lemma clip_lawful (x : SourceCounters n K d)
    (q w p w' p' : ℝ) (dest : SourceAttempt → SourceCounters (n + 1) K d → ℝ)
    (hw' : w' ∈ Set.Icc 0 w) (hp' : p' ∈ Set.Icc 0 p)
    (hLaw : ∀ a y, counterAttemptMass q w p dest a y ≠ 0 → x.Lawful a y)
    (a : SourceAttempt) (y : SourceCounters (n + 1) K d)
    (h : clipCounterAttemptMass q w p w' p' dest removeFailure removeWin a y ≠ 0) :
    x.Lawful a y := by
  cases a with
  | keep =>
    by_cases hKeep : counterAttemptMass q w p dest .keep y = 0
    · simp only [counterAttemptMass, counterAttemptRate] at hKeep
      simp only [clipCounterAttemptMass, hKeep, zero_add] at h
      obtain ⟨z, rfl, hz⟩ := pushCounterMass_ne_zero (right_ne_zero_of_mul h)
      exact lawful_removeFailure (hLaw .keepFailure z (mul_ne_zero_of_removed_ne_zero hp' h hz))
    · exact hLaw .keep y hKeep
  | keepFailure =>
    exact hLaw .keepFailure y (mul_ne_zero_of_scaled_ne_zero hp' h)
  | testLoss =>
    by_cases hLoss : counterAttemptMass q w p dest .testLoss y = 0
    · simp only [counterAttemptMass, counterAttemptRate] at hLoss
      simp only [clipCounterAttemptMass, hLoss, zero_add] at h
      obtain ⟨z, rfl, hz⟩ := pushCounterMass_ne_zero (right_ne_zero_of_mul h)
      exact lawful_removeWin (hLaw .testWin z (mul_ne_zero_of_removed_ne_zero hw' h hz))
    · exact hLaw .testLoss y hLoss
  | testWin =>
    exact hLaw .testWin y (mul_ne_zero_of_scaled_ne_zero hw' h)

end SourceCounters

/-- The original one-time counter marginals are propagated by the current-counter conditional
transition laws. Rates are the conditional win and failure probabilities within their branches. -/
def sourceCounterKernel {K d : ℕ} (q : ℝ)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (dest : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (i : ℕ) (x : SourceCounters i K d) : SourceCounters (i + 1) K d → ℝ :=
  eraseCounterAttempt (counterAttemptMass q (w i x) (p i x) (dest i x))

/-- Exact-drift comparison for the finite counter process of Section 12. Conditional destination
laws describe each of the four outcomes. At common states the comparison downgrades removed wins
and failures and keeps the other recorded counters. At rare states it makes a quiet keep or
a test loss. Total variation is charged against the original one-time marginals. -/
theorem sourceCounterComparison {K d : ℕ} (N R : ℕ)
    (μ : SourceCounters 0 K d → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (dest : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (q ω r C₀ ε γ : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hw : ∀ i x, w i x ∈ Set.Icc 0 1) (hp : ∀ i x, p i x ∈ Set.Icc 0 1)
    (hDest : ∀ i x a y, 0 ≤ dest i x a y) (hDestNorm : ∀ i x a, ∑ y, dest i x a y = 1)
    (hLawful : ∀ i x a y,
      counterAttemptMass q (w i x) (p i x) (dest i x) a y ≠ 0 → x.Lawful a y)
    (hEvents : ∑ i ∈ Finset.range N, Fintype.card (SourceCounters i K d) ≤ R)
    (hApprox : ∀ i < N, ∀ x, γ ≤ runFiniteKernels μ (sourceCounterKernel q w p dest) i x →
      w i x ≤ ω + ε ∧ p i x ≤ r * C₀ * (ω - w i x) + r * ε) :
    ∃ (J : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
      (w' p' : (i : ℕ) → SourceCounters i K d → ℝ),
      (∀ i x a y, 0 ≤ J i x a y ∧ (J i x a y ≠ 0 → x.Lawful a y)) ∧
      (∀ i x a, ∑ y, J i x a y = counterAttemptRate q (w' i x) (p' i x) a) ∧
      (∀ i x, w' i x ∈ Set.Icc 0 ω ∧ p' i x ∈ Set.Icc 0 (r * C₀ * (ω - w' i x)) ∧
        p' i x ≤ 1) ∧
      finiteTvDist (runFiniteKernels μ (sourceCounterKernel q w p dest) N)
        (runFiniteKernels μ (fun i x => eraseCounterAttempt (J i x)) N) ≤ R * γ + 2 * N * ε := by
  classical
  let Original := sourceCounterKernel q w p dest
  let rare (i : ℕ) : Finset (SourceCounters i K d) := if i < N then
    Finset.univ.filter (fun x => runFiniteKernels μ Original i x < γ) else Finset.univ
  let w' (i : ℕ) (x : SourceCounters i K d) := if x ∈ rare i then 0 else clippedWin ω (w i x)
  let p' (i : ℕ) (x : SourceCounters i K d) := if x ∈ rare i then 0 else clippedFailure r ε (p i x)
  let J (i : ℕ) (x : SourceCounters i K d) :=
    if x ∈ rare i then x.rareAttemptMass q else
      clipCounterAttemptMass q (w i x) (p i x) (w' i x) (p' i x) (dest i x)
        SourceCounters.removeFailure SourceCounters.removeWin
  let Compare (i : ℕ) (x : SourceCounters i K d) := eraseCounterAttempt (J i x)
  have hClipped (i : ℕ) (x : SourceCounters i K d) (hx : x ∉ rare i) :
      (w' i x ∈ Set.Icc 0 ω ∧ 0 ≤ w i x - w' i x ∧ w i x - w' i x ≤ ε) ∧
      (p' i x ∈ Set.Icc 0 (r * C₀ * (ω - w' i x)) ∧
        0 ≤ p i x - p' i x ∧ p i x - p' i x ≤ r * ε) := by
    have hi : i < N := by
      by_contra hi
      exact hx (by simp [rare, hi])
    have hCommon : γ ≤ runFiniteKernels μ Original i x := by
      apply le_of_not_gt
      intro hLt
      exact hx (by simp [rare, hi, hLt])
    have hh := hApprox i hi x hCommon
    simpa only [w', p', if_neg hx] using
      counter_clip_rates ω (w i x) (p i x) r C₀ ε hω (hw i x) (hp i x) hr hC hε hh.1 hh.2
  have hProperties (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt)
      (y : SourceCounters (i + 1) K d) :
      0 ≤ J i x a y ∧ (J i x a y ≠ 0 → x.Lawful a y) := by
    by_cases hx : x ∈ rare i
    · simp only [J, if_pos hx]
      exact ⟨SourceCounters.rareAttemptMass_nonneg hq x a y,
        SourceCounters.rareAttemptMass_lawful q x a y⟩
    · simp only [J, if_neg hx]
      obtain ⟨⟨hw', hwUp, _⟩, ⟨hp', hpUp, _⟩⟩ := hClipped i x hx
      have hW : w' i x ∈ Set.Icc 0 (w i x) := ⟨hw'.1, sub_nonneg.mp hwUp⟩
      have hP : p' i x ∈ Set.Icc 0 (p i x) := ⟨hp'.1, sub_nonneg.mp hpUp⟩
      exact ⟨clipCounterAttemptMass_nonneg _ _ _ _ _ _ _ _ (hDest i x) hq (hw i x)
        (hp i x) hW hP a y, SourceCounters.clip_lawful x _ _ _ _ _ _ hW hP (hLawful i x) a y⟩
  have hJoint (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) :
      ∑ y, J i x a y = counterAttemptRate q (w' i x) (p' i x) a := by
    by_cases hx : x ∈ rare i
    · simpa only [J, w', p', if_pos hx] using SourceCounters.sum_rareAttemptMass q x a
    · simp only [J, if_neg hx]
      exact sum_clipCounterAttemptMass _ _ _ _ _ _ _ _ (hDestNorm i x) a
  have hRates (i : ℕ) (x : SourceCounters i K d) :
      w' i x ∈ Set.Icc 0 ω ∧ p' i x ∈ Set.Icc 0 (r * C₀ * (ω - w' i x)) ∧
        p' i x ≤ 1 := by
    by_cases hx : x ∈ rare i
    · simp only [w', p', if_pos hx, sub_zero]
      exact ⟨⟨le_rfl, hω.1⟩, ⟨le_rfl, mul_nonneg (mul_nonneg hr.1 hC) hω.1⟩, zero_le_one⟩
    · have h := hClipped i x hx
      exact ⟨h.1.1, h.2.1, (sub_nonneg.mp h.2.2.1).trans (hp i x).2⟩
  refine ⟨J, w', p', hProperties, hJoint, hRates, ?_⟩
  have hOriginalPos (i : ℕ) (x : SourceCounters i K d) (y : SourceCounters (i + 1) K d) :
      0 ≤ Original i x y :=
    eraseCounterAttempt_nonneg (fun a z =>
      counterAttemptMass_nonneg _ _ _ _ (hDest i x) hq (hw i x) (hp i x) a z) y
  have hOriginalNorm (i : ℕ) (x : SourceCounters i K d) : ∑ y, Original i x y = 1 :=
    eraseCounterAttempt_norm _ _ _ (fun a => sum_counterAttemptMass _ _ _ _ (hDestNorm i x) a)
  have hComparePos (i : ℕ) (x : SourceCounters i K d) (y : SourceCounters (i + 1) K d) :
      0 ≤ Compare i x y := eraseCounterAttempt_nonneg (fun a z => (hProperties i x a z).1) y
  have hCompareNorm (i : ℕ) (x : SourceCounters i K d) : ∑ y, Compare i x y = 1 :=
    eraseCounterAttempt_norm q (w' i x) (p' i x) (hJoint i x)
  have hCommonTV (i : ℕ) (x : SourceCounters i K d) (hx : x ∉ rare i) :
      finiteTvDist (Original i x) (Compare i x) ≤ 2 * ε := by
    obtain ⟨⟨_, hW, hWε⟩, ⟨_, hP, hPε⟩⟩ := hClipped i x hx
    simp only [Original, Compare, sourceCounterKernel, J, if_neg hx]
    refine (counter_clip_row_tv_le _ _ _ _ _ _ _ _ (hDest i x) (hDestNorm i x)
      hq (sub_nonneg.mp hW) (sub_nonneg.mp hP)).trans ?_
    have hPε' := hPε.trans (mul_le_of_le_one_left hε hr.2)
    calc
      _ ≤ q * ε + (1 - q) * ε := add_le_add (mul_le_mul_of_nonneg_left hPε' hq.1)
        (mul_le_mul_of_nonneg_left hWε (sub_nonneg.mpr hq.2))
      _ ≤ _ := by linarith
  have hTerminal := finiteTvDist_rare_transition_run_le μ Original Compare hμ hμNorm hOriginalPos
    hOriginalNorm hComparePos hCompareNorm rare (fun _ => 2 * ε) (fun _ => by positivity)
    hCommonTV N
  have hRareMass : (∑ i ∈ Finset.range N, ∑ x ∈ rare i, runFiniteKernels μ Original i x) ≤ R * γ := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, (Fintype.card (SourceCounters i K d) : ℝ) * γ := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ ∑ _x ∈ rare i, γ := by
            apply Finset.sum_le_sum
            intro x hx
            exact (by simpa only [rare, if_pos (Finset.mem_range.mp hi), Finset.mem_filter,
              Finset.mem_univ, true_and] using hx : runFiniteKernels μ Original i x < γ).le
          _ ≤ _ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (rare i)) hγ
      _ = (↑(∑ i ∈ Finset.range N, Fintype.card (SourceCounters i K d)) : ℝ) * γ := by
        rw [← Finset.sum_mul]
        norm_cast
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hEvents) hγ
  refine hTerminal.trans ?_
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith only [hRareMass]

end QSampVerif
