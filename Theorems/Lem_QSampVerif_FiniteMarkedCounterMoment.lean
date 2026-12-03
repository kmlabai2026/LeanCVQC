import Theorems.Lem_QSampVerif_SourceCounterMarginals

set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace QSampVerif

private def keepOnly {i K d : ℕ} (x : SourceCounters i K d) : SourceCounters (i+1) K d :=
  ⟨x.tests.castSucc, x.wins.castSucc, x.keeps.succ, x.marks, x.failures, x.aborted⟩

private def testOnly {i K d : ℕ} (x : SourceCounters i K d) : SourceCounters (i+1) K d :=
  ⟨x.tests.succ, x.wins.castSucc, x.keeps.castSucc, x.marks, x.failures, x.aborted⟩

private noncomputable def laterJoint {i K d : ℕ} (q : ℝ) (mass : SourceCounters i K d → ℝ)
    (x : SourceCounters i K d) : SourceAttempt → SourceCounters (i+1) K d → ℝ
  | .keep => fun y => if y = keepOnly x then mass x * q else 0
  | .testLoss => fun y => if y = testOnly x then mass x * (1-q) else 0
  | _ => fun _ => 0

private theorem laterJoint_nonneg {i K d : ℕ} (q : ℝ) (mass : SourceCounters i K d → ℝ)
    (hq : q ∈ Set.Icc 0 1) (hMass : ∀ x, 0 ≤ mass x) (x : SourceCounters i K d)
    (a : SourceAttempt) (y : SourceCounters (i+1) K d) : 0 ≤ laterJoint q mass x a y := by
  cases a <;> simp only [laterJoint] <;> (try split) <;>
    first | exact le_rfl | exact mul_nonneg (hMass x) hq.1 | exact mul_nonneg (hMass x) (sub_nonneg.mpr hq.2)

private theorem laterJoint_lawful {i K d : ℕ} (q : ℝ) (mass : SourceCounters i K d → ℝ) (x : SourceCounters i K d)
    (a : SourceAttempt) (y : SourceCounters (i+1) K d) (h : laterJoint q mass x a y ≠ 0) : x.Lawful a y := by
  cases a
  case keep =>
    have hy : y = keepOnly x := by
      by_contra hne
      exact h (if_neg hne)
    subst y
    exact ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩
  case testLoss =>
    have hy : y = testOnly x := by
      by_contra hne
      exact h (if_neg hne)
    subst y
    exact ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩
  all_goals exact (h rfl).elim

private theorem laterJoint_rate {i K d : ℕ} (q : ℝ) (mass : SourceCounters i K d → ℝ) (x : SourceCounters i K d)
    (a : SourceAttempt) : (∑ y, laterJoint q mass x a y) = mass x * counterAttemptRate q 0 0 a := by
  classical
  cases a <;> simp [laterJoint, counterAttemptRate]

private noncomputable def extendMass {K d : ℕ} (N : ℕ) (q : ℝ)
    (mass : (i : ℕ) → SourceCounters i K d → ℝ) : (i : ℕ) → SourceCounters i K d → ℝ
  | 0 => mass 0
  | i+1 => fun y => if i < N then mass (i+1) y else
    ∑ x, eraseCounterAttempt (laterJoint q (extendMass N q mass i) x) y

private theorem extendMass_eq {K d : ℕ} (N : ℕ) (q : ℝ) (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (i : ℕ) (hi : i ≤ N) : extendMass N q mass i = mass i := by
  cases i with
  | zero => rfl
  | succ i => funext y; exact if_pos (by omega)

private theorem extendMass_nonneg {K d : ℕ} (N : ℕ) (q : ℝ) (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (hq : q ∈ Set.Icc 0 1) (hMass : ∀ i ≤ N, ∀ x, 0 ≤ mass i x) :
    ∀ i x, 0 ≤ extendMass N q mass i x := by
  intro i
  induction i with
  | zero => exact hMass 0 (Nat.zero_le _)
  | succ i ih =>
    intro y
    simp only [extendMass]
    split
    · exact hMass _ (by omega) _
    · apply Finset.sum_nonneg
      intro x _
      unfold eraseCounterAttempt
      positivity [laterJoint_nonneg q (extendMass N q mass i) hq ih x .keep y,
        laterJoint_nonneg q (extendMass N q mass i) hq ih x .keepFailure y,
        laterJoint_nonneg q (extendMass N q mass i) hq ih x .testLoss y,
        laterJoint_nonneg q (extendMass N q mass i) hq ih x .testWin y]

/-- The weighted comparison only uses recorded transitions of the finite
actual experiment, up to its declared stopping time. -/
theorem recordedSourceWeightedAcceptedMoment_finite {K d : ℕ} (N : ℕ) (hK : K ≤ N) (hD : d ≤ N)
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i+1) K d → ℝ)
    (hMass : ∀ i ≤ N, ∀ x, 0 ≤ mass i x) (hNorm : ∑ x, mass 0 x = 1)
    (hInit : ∀ x, mass 0 x ≠ 0 → x.failures.val = 0)
    (hPos : ∀ i < N, ∀ x a y, 0 ≤ joint i x a y)
    (hLegal : ∀ i < N, ∀ x a y, joint i x a y ≠ 0 → x.Lawful a y)
    (hNext : ∀ i < N, ∀ y, mass (i+1) y = ∑ x, eraseCounterAttempt (joint i x) y)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (q ω r C₀ ε γ L s v δ : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hw : ∀ i < N, ∀ x, w i x ∈ Set.Icc 0 1) (hp : ∀ i < N, ∀ x, p i x ∈ Set.Icc 0 1)
    (hRate : ∀ i < N, ∀ x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : ∀ i < N, ∀ x, mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (hApprox : ∀ i < N, ∀ x, γ ≤ mass i x → w i x ≤ ω + ε ∧ p i x ≤ r * C₀ * (ω - w i x) + r * ε)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * C₀ * (Real.exp s - 1) ≤ L) (hBalance : (1-q) * v = 2 * q * L) :
    (∑ x, mass N x * sourceAcceptedPayoff ω s (δ * N) x) ≤
      Real.exp (v * δ * N + N * v^2 / 8) + Real.exp (s*d) * (((2 * (N+1)^7 : ℕ) : ℝ)*γ + 2*N*ε) := by
  let μ := extendMass N q mass
  let trans (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) (y : SourceCounters (i+1) K d) :=
    if i < N then joint i x a y else laterJoint q (μ i) x a y
  let ws (i : ℕ) (x : SourceCounters i K d) := if i < N then w i x else 0
  let ps (i : ℕ) (x : SourceCounters i K d) := if i < N then p i x else 0
  have hBefore (i : ℕ) (hi : i ≤ N) : μ i = mass i := extendMass_eq N q mass i hi
  have hNonneg := extendMass_nonneg N q mass hq hMass
  have hPos' i x a y : 0 ≤ trans i x a y := by
    by_cases hi : i < N
    · simp only [trans, hi, if_true]
      exact hPos i hi x a y
    · simp only [trans, hi, if_false]
      exact laterJoint_nonneg q (μ i) hq (hNonneg i) x a y
  have hLegal' i x a y (h : trans i x a y ≠ 0) : x.Lawful a y := by
    by_cases hi : i < N
    · simp only [trans, hi, if_true] at h
      exact hLegal i hi x a y h
    · simp only [trans, hi, if_false] at h
      exact laterJoint_lawful q (μ i) x a y h
  have hNext' i y : μ (i+1) y = ∑ x, eraseCounterAttempt (trans i x) y := by
    by_cases hi : i < N
    · rw [hBefore _ (by omega), hNext i hi y]
      apply Finset.sum_congr rfl
      intro x _
      simp only [eraseCounterAttempt, trans, hi, if_true]
    · change extendMass N q mass (i+1) y = _
      simp only [extendMass, hi, if_false, trans, eraseCounterAttempt, μ]
  have hw' i x : ws i x ∈ Set.Icc 0 1 := by
    by_cases hi : i < N
    · simpa [ws, hi] using hw i hi x
    · simp [ws, hi]
  have hp' i x : ps i x ∈ Set.Icc 0 1 := by
    by_cases hi : i < N
    · simpa [ps, hi] using hp i hi x
    · simp [ps, hi]
  have hRate' i x a : (∑ y, trans i x a y) = μ i x * counterAttemptRate q (ws i x) (ps i x) a := by
    by_cases hi : i < N
    · simpa only [trans, ws, ps, hi, if_true, hBefore i hi.le] using hRate i hi x a
    · simpa only [trans, ws, ps, hi, if_false] using laterJoint_rate q (μ i) x a
  have hZero' i x (hx : μ i x = 0) : ws i x = 0 ∧ ps i x = 0 := by
    by_cases hi : i < N
    · simpa only [ws, ps, hi, if_true] using hZero i hi x ((congrFun (hBefore i hi.le) x).symm.trans hx)
    · simp [ws, ps, hi]
  have hApprox' (i : ℕ) (hi : i < N) (x : SourceCounters i K d) (hx : γ ≤ μ i x) : ws i x ≤ ω + ε ∧ ps i x ≤ r * C₀ * (ω - ws i x) + r * ε := by
    have hsmall : i < N := hi
    simpa only [ws, ps, hsmall, if_true] using hApprox i hi x (by simpa only [hBefore i hsmall.le] using hx)
  have hBound := recordedSourceWeightedAcceptedMoment N hK hD μ trans hPos' hLegal' (hNonneg 0)
    hNorm hInit hNext' ws ps q ω r C₀ ε γ L s v δ hq hω hr hC hε hγ hw' hp' hRate' hZero' hApprox'
      hs hv hvLog hCost hBalance
  rwa [hBefore N le_rfl] at hBound

end QSampVerif
