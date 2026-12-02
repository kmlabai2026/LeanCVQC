import Theorems.Lem_QSampVerif_ApproximateUniform
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

/-- Total variation on a finite alphabet. -/
noncomputable def finiteTvDist {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |μ x - ν x|

/-- The output weights when a kernel is applied to input weights. -/
noncomputable def applyFiniteKernel {α β : Type*} [Fintype α]
    (μ : α → ℝ) (K : α → β → ℝ) : β → ℝ :=
  fun y => ∑ x, μ x * K x y

private lemma finiteTvDist_triangle {α : Type*} [Fintype α] (μ ν ξ : α → ℝ) :
    finiteTvDist μ ξ ≤ finiteTvDist μ ν + finiteTvDist ν ξ := by
  unfold finiteTvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => abs_sub_le (μ x) (ν x) (ξ x)) (by norm_num)

private lemma applyFiniteKernel_nonneg {α β : Type*} [Fintype α]
    {μ : α → ℝ} {K : α → β → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) :
    ∀ y, 0 ≤ applyFiniteKernel μ K y :=
  fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hK x y)

private lemma sum_applyFiniteKernel {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) {K : α → β → ℝ} (hK : ∀ x, ∑ y, K x y = 1) :
    ∑ y, applyFiniteKernel μ K y = ∑ x, μ x := by
  simp only [applyFiniteKernel]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hK, mul_one]

/-- A stochastic kernel cannot increase total variation, including when the state is an entire
transcript on which the next transition may depend. -/
theorem finiteTvDist_applyFiniteKernel_le {α β : Type*} [Fintype α] [Fintype β]
    (μ ν : α → ℝ) (K : α → β → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hNorm : ∀ x, ∑ y, K x y = 1) :
    finiteTvDist (applyFiniteKernel μ K) (applyFiniteKernel ν K) ≤ finiteTvDist μ ν := by
  unfold finiteTvDist
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, |μ x - ν x| * K x y := by
      apply Finset.sum_le_sum
      intro y _
      simp only [applyFiniteKernel, ← Finset.sum_sub_distrib, ← sub_mul]
      simpa only [abs_mul, abs_of_nonneg (hK _ _)] using
        Finset.abs_sum_le_sum_abs (fun x => (μ x - ν x) * K x y) Finset.univ
    _ = ∑ x, |μ x - ν x| := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hNorm, mul_one]

private lemma finiteTvDist_replaceKernel_le {α β : Type*} [Fintype α] [Fintype β]
    (ν : α → ℝ) (K L : α → β → ℝ) (hν : ∀ x, 0 ≤ ν x) :
    finiteTvDist (applyFiniteKernel ν K) (applyFiniteKernel ν L) ≤
      ∑ x, ν x * finiteTvDist (K x) (L x) := by
  unfold finiteTvDist
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ y, ∑ x, ν x * |K x y - L x y| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro y _
      simp only [applyFiniteKernel, ← Finset.sum_sub_distrib, ← mul_sub]
      simpa only [abs_mul, abs_of_nonneg (hν _)] using
        Finset.abs_sum_le_sum_abs (fun x => ν x * (K x y - L x y)) Finset.univ
    _ = _ := by
      rw [Finset.sum_comm]
      conv_lhs =>
        simp only [← Finset.mul_sum]
        rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- An input error and a uniform per-state transition error add over one adaptive round. -/
theorem finiteTvDist_adaptive_round_le {α β : Type*} [Fintype α] [Fintype β]
    (μ ν : α → ℝ) (K L : α → β → ℝ) (hν : ∀ x, 0 ≤ ν x) (hνNorm : ∑ x, ν x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hKNorm : ∀ x, ∑ y, K x y = 1)
    (ε : ℝ) (hError : ∀ x, finiteTvDist (K x) (L x) ≤ ε) :
    finiteTvDist (applyFiniteKernel μ K) (applyFiniteKernel ν L) ≤ finiteTvDist μ ν + ε := by
  refine (finiteTvDist_triangle _ (applyFiniteKernel ν K) _).trans (add_le_add
    (finiteTvDist_applyFiniteKernel_le μ ν K hK hKNorm)
    ((finiteTvDist_replaceKernel_le ν K L hν).trans ?_))
  calc
    _ ≤ ∑ x, ν x * ε := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hError x) (hν x)
    _ = ε := by rw [← Finset.sum_mul, hνNorm, one_mul]

/-- Propagate input weights through a sequence of adaptive finite-state transitions. The state
type may grow as the history grows. -/
noncomputable def runFiniteKernels {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (μ : State 0 → ℝ) (K : (i : ℕ) → State i → State (i + 1) → ℝ) :
    (r : ℕ) → State r → ℝ
  | 0 => μ
  | r + 1 => applyFiniteKernel (runFiniteKernels μ K r) (K r)

private lemma runFiniteKernels_distribution {State : ℕ → Type*} [∀ i, Fintype (State i)]
    {ν : State 0 → ℝ} {L : (i : ℕ) → State i → State (i + 1) → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hνNorm : ∑ x, ν x = 1)
    (hL : ∀ i x y, 0 ≤ L i x y) (hLNorm : ∀ i x, ∑ y, L i x y = 1) (r : ℕ) :
    (∀ x, 0 ≤ runFiniteKernels ν L r x) ∧ (∑ x, runFiniteKernels ν L r x = 1) := by
  induction r with
  | zero => exact ⟨hν, hνNorm⟩
  | succ r ih =>
    exact ⟨applyFiniteKernel_nonneg ih.1 (hL r),
      (sum_applyFiniteKernel (runFiniteKernels ν L r) (hLNorm r)).trans ih.2⟩

/-- Adaptive rounds accumulate at most the sum of their total variation errors. -/
theorem finiteTvDist_adaptive_run_le {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (μ ν : State 0 → ℝ) (K L : (i : ℕ) → State i → State (i + 1) → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hνNorm : ∑ x, ν x = 1)
    (hK : ∀ i x y, 0 ≤ K i x y) (hKNorm : ∀ i x, ∑ y, K i x y = 1)
    (hL : ∀ i x y, 0 ≤ L i x y) (hLNorm : ∀ i x, ∑ y, L i x y = 1)
    (ε : ℕ → ℝ) (hError : ∀ i x, finiteTvDist (K i x) (L i x) ≤ ε i) (r : ℕ) :
    finiteTvDist (runFiniteKernels μ K r) (runFiniteKernels ν L r) ≤
      finiteTvDist μ ν + ∑ i ∈ Finset.range r, ε i := by
  induction r with
  | zero => simp [runFiniteKernels]
  | succ r ih =>
    obtain ⟨hνr, hνrNorm⟩ := runFiniteKernels_distribution hν hνNorm hL hLNorm r
    rw [runFiniteKernels, runFiniteKernels, Finset.sum_range_succ, ← add_assoc]
    exact (finiteTvDist_adaptive_round_le _ _ _ _ hνr hνrNorm (hK r) (hKNorm r)
      (ε r) (hError r)).trans (add_le_add ih le_rfl)

/-- The per-state errors can be charged against the original path marginals. This lets the
counter comparison in Section 12 charge rare events by their original probability. -/
theorem finiteTvDist_adaptive_run_weighted_le {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (μ ν : State 0 → ℝ) (K L : (i : ℕ) → State i → State (i + 1) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hK : ∀ i x y, 0 ≤ K i x y) (hKNorm : ∀ i x, ∑ y, K i x y = 1)
    (hL : ∀ i x y, 0 ≤ L i x y) (hLNorm : ∀ i x, ∑ y, L i x y = 1)
    (r : ℕ) :
    finiteTvDist (runFiniteKernels μ K r) (runFiniteKernels ν L r) ≤
      finiteTvDist μ ν + ∑ i ∈ Finset.range r,
        ∑ x, runFiniteKernels μ K i x * finiteTvDist (K i x) (L i x) := by
  induction r with
  | zero => simp [runFiniteKernels]
  | succ r ih =>
    let μr := runFiniteKernels μ K r
    let νr := runFiniteKernels ν L r
    have hμr : ∀ x, 0 ≤ μr x := (runFiniteKernels_distribution hμ hμNorm hK hKNorm r).1
    rw [runFiniteKernels, runFiniteKernels, Finset.sum_range_succ, ← add_assoc]
    apply (finiteTvDist_triangle _ (applyFiniteKernel μr (L r)) _).trans
    rw [add_comm (finiteTvDist (applyFiniteKernel μr (K r)) _)]
    exact add_le_add ((finiteTvDist_applyFiniteKernel_le μr νr (L r) (hL r) (hLNorm r)).trans ih)
      (finiteTvDist_replaceKernel_le μr (K r) (L r) hμr)

private theorem finiteTvDist_le_one {α : Type*} [Fintype α] (μ ν : α → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hν : ∀ x, 0 ≤ ν x) (hνNorm : ∑ x, ν x = 1) : finiteTvDist μ ν ≤ 1 := by
  unfold finiteTvDist
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ x, (μ x + ν x) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun x _ => (abs_le.mpr ⟨by linarith [hμ x], by linarith [hν x]⟩)
    _ = 1 := by rw [Finset.sum_add_distrib, hμNorm, hνNorm]; norm_num

/-- For two processes with the same initial law, the terminal error is bounded by the sum of
the common-state transition errors and the original probability mass of the rare states. -/
theorem finiteTvDist_rare_transition_run_le {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (μ : State 0 → ℝ) (K L : (i : ℕ) → State i → State (i + 1) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (hK : ∀ i x y, 0 ≤ K i x y) (hKNorm : ∀ i x, ∑ y, K i x y = 1)
    (hL : ∀ i x y, 0 ≤ L i x y) (hLNorm : ∀ i x, ∑ y, L i x y = 1)
    (rare : (i : ℕ) → Finset (State i)) (ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hRate : ∀ i x, x ∉ rare i → finiteTvDist (K i x) (L i x) ≤ ε i) (r : ℕ) :
    finiteTvDist (runFiniteKernels μ K r) (runFiniteKernels μ L r) ≤
      ∑ i ∈ Finset.range r, (ε i + ∑ x ∈ rare i, runFiniteKernels μ K i x) := by
  classical
  refine (finiteTvDist_adaptive_run_weighted_le μ μ K L hμ hμNorm hK hKNorm hL hLNorm r).trans ?_
  have hInitial : finiteTvDist μ μ = 0 := by simp [finiteTvDist]
  rw [hInitial, zero_add]
  apply Finset.sum_le_sum
  intro i _
  let μi := runFiniteKernels μ K i
  obtain ⟨hNonneg, hNorm⟩ := runFiniteKernels_distribution hμ hμNorm hK hKNorm i
  calc
    _ ≤ ∑ x, μi x * (ε i + if x ∈ rare i then 1 else 0) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hNonneg x)
      by_cases hx : x ∈ rare i
      · simp only [hx, if_true]
        exact (finiteTvDist_le_one _ _ (hK i x) (hKNorm i x) (hL i x) (hLNorm i x)).trans
          (le_add_of_nonneg_left (hε i))
      · simpa [hx] using hRate i x hx
    _ = ε i + ∑ x ∈ rare i, μi x := by
      simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
      change (∑ x, runFiniteKernels μ K i x) * ε i + _ = _
      rw [hNorm, one_mul]

/-- Replacing a uniform draw with a fixed number of fair bits incurs only the ticket bound,
even when each sampled outcome has its own subsequent stochastic transition. -/
theorem finiteTvDist_after_residueTicket_le {β : Type*} [Fintype β] (k n : ℕ) [NeZero n]
    (K : Fin n → β → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hKNorm : ∀ x, ∑ y, K x y = 1) :
    finiteTvDist
      (applyFiniteKernel
        (fun j => (Fintype.card {i : Fin (2 ^ k) // residueTicket i = j} : ℝ) / (2 ^ k : ℕ)) K)
      (applyFiniteKernel (fun _ => 1 / n) K) ≤ (n : ℝ) / (2 * 2 ^ k) :=
  (finiteTvDist_applyFiniteKernel_le _ _ K hK hKNorm).trans (residueTicket_totalVariation_le k n)

theorem hasSum_read_history {α : Type*} [Fintype α]
    (read : α → Option Str) (μ : α → ℝ) :
    HasSum (fun z => ∑ x, if read x = z then μ x else 0) (∑ x, μ x) := by
  exact hasSum_sum fun x _ => by
    simpa only [eq_comm] using hasSum_ite_eq (read x) (μ x)

/-- Reading a finite history as a verifier output cannot increase total variation. -/
theorem tvDist_read_history_le {α : Type*} [Fintype α]
    (read : α → Option Str) (μ ν : α → ℝ) :
    tvDist (fun z => ∑ x, if read x = z then μ x else 0)
      (fun z => ∑ x, if read x = z then ν x else 0) ≤ finiteTvDist μ ν := by
  let d (z : Option Str) :=
    |(∑ x, if read x = z then μ x else 0) - (∑ x, if read x = z then ν x else 0)|
  let g (z : Option Str) := ∑ x, if read x = z then |μ x - ν x| else 0
  have hSum : HasSum g (∑ x, |μ x - ν x|) := hasSum_read_history read (fun x => |μ x - ν x|)
  have hPoint (z : Option Str) : d z ≤ g z := by
    unfold d g
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    split_ifs <;> simp
  have hd := Summable.of_nonneg_of_le (fun z => abs_nonneg _) hPoint hSum.summable
  change (1 / 2 : ℝ) * (∑' z, d z) ≤ (1 / 2 : ℝ) * ∑ x, |μ x - ν x|
  rw [← hSum.tsum_eq]
  exact mul_le_mul_of_nonneg_left (hd.tsum_le_tsum hPoint hSum.summable) (by norm_num)

private lemma summable_bounded_product {α : Type*} {μ f : α → ℝ} (hμ : Summable μ)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Summable (fun x => μ x * f x) := by
  apply summable_abs_iff.mp
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
    rw [abs_mul, mul_comm |μ x|]
    exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)) (hμ.abs.mul_left B)

/-- A test with values in `[0, 1]` changes its acceptance probability by at most total variation. -/
theorem abs_test_expectation_sub_le_tvDist {μ ν : Option Str → ℝ} (f : Option Str → ℝ)
    (hμ : HasSum μ 1) (hν : HasSum ν 1) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    |∑' z, μ z * f z - ∑' z, ν z * f z| ≤ tvDist μ ν := by
  let d (z : Option Str) := μ z - ν z
  have hd : Summable d := hμ.summable.sub hν.summable
  have hdZero : ∑' z, d z = 0 := by
    dsimp only [d]
    rw [hμ.summable.tsum_sub hν.summable, hμ.tsum_eq, hν.tsum_eq, sub_self]
  have hfAbs (z : Option Str) : |f z| ≤ 1 := (abs_of_nonneg (hf z).1).trans_le (hf z).2
  have hCentered (z : Option Str) : |f z - (1 / 2 : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [(hf z).1, (hf z).2]
  have hSub := (summable_bounded_product hμ.summable hfAbs).tsum_sub
      (summable_bounded_product hν.summable hfAbs)
  simp only [← sub_mul] at hSub
  have hShift : (∑' z, d z * (f z - 1 / 2)) = ∑' z, d z * f z := by
    simp only [mul_sub, (summable_bounded_product hd hfAbs).tsum_sub (hd.mul_right _),
      hd.tsum_mul_right, hdZero, zero_mul, sub_zero]
  rw [← hSub]
  change |∑' z, d z * f z| ≤ _
  rw [← hShift, ← Real.norm_eq_abs]
  have hBound : HasSum (fun z => (1 / 2 : ℝ) * |d z|)
      ((1 / 2 : ℝ) * ∑' z, |d z|) := hd.abs.hasSum.mul_left _
  exact tsum_of_norm_bounded hBound fun z => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm |d z|]
    exact mul_le_mul_of_nonneg_right (hCentered z) (abs_nonneg _)

theorem abs_reject_sub_le_tvDist {μ ν : Option Str → ℝ} (hμ : HasSum μ 1) (hν : HasSum ν 1) :
    |μ none - ν none| ≤ tvDist μ ν := by
  have h := abs_test_expectation_sub_le_tvDist (fun z => if z = none then 1 else 0)
    hμ hν (fun z => by split <;> norm_num)
  simpa only [mul_ite, mul_one, mul_zero, tsum_ite_eq] using h

theorem advantage_le_tvDist (D : QDistinguisher) {μ ν : Option Str → ℝ}
    (hμ : HasSum μ 1) (hν : HasSum ν 1) : advantage D μ ν ≤ tvDist μ ν :=
  abs_test_expectation_sub_le_tvDist D.accept hμ hν D.accept_bounds

/-- Preserve rejection and independently resample each accepted output from the target law.
This also applies to experiments that use exact uniform draws. -/
noncomputable def resampledDist (C : TargetCircuit) (μ : Option Str → ℝ) : Option Str → ℝ
  | none => μ none
  | some s => (1 - μ none) * C.pushSome (some s)

theorem idealDist_eq_resampledDist (V : ClassicalVerifier) (P : Prover) (lam : ℕ)
    (C : TargetCircuit) : idealDist V P lam C = resampledDist C (outDist V P lam C) := by
  funext z
  cases z with
  | none => exact idealDist_none V P lam C
  | some s =>
    simp only [idealDist, resampledDist]
    rw [show acceptProb V P lam C = 1 - outDist V P lam C none by
      linarith [acceptProb_add_reject V P lam C]]

private theorem resampledDist_hasSum (C : TargetCircuit) (μ : Option Str → ℝ) :
    HasSum (resampledDist C μ) 1 := by
  have h := hasSum_option_real (resampledDist C μ)
    (C.pushSome_hasSum_some.mul_left (1 - μ none))
  simpa only [resampledDist, mul_one, sub_add_cancel] using h

/-- The ideal experiments differ only through the change in rejection probability. -/
theorem tvDist_resampledDist_eq_reject_difference (C : TargetCircuit) (μ ν : Option Str → ℝ) :
    tvDist (resampledDist C μ) (resampledDist C ν) = |μ none - ν none| := by
  let r := |μ none - ν none|
  have hAcceptEq : (1 - μ none) - (1 - ν none) = -(μ none - ν none) := by ring
  have hAccept (s : Str) :
      |resampledDist C μ (some s) - resampledDist C ν (some s)| =
        r * C.pushSome (some s) := by
    simp only [resampledDist, ← sub_mul, hAcceptEq, abs_mul, abs_neg,
      abs_of_nonneg (C.pushSome_nonneg (some s)), r]
  let d (z : Option Str) := |resampledDist C μ z - resampledDist C ν z|
  have hSum : HasSum d (r + r) := by
    change HasSum d (r + d none)
    apply hasSum_option_real
    simpa only [d, hAccept, mul_one] using C.pushSome_hasSum_some.mul_left r
  change (1 / 2 : ℝ) * (∑' z, d z) = r
  rw [hSum.tsum_eq]
  ring

private lemma advantage_triangle (D : QDistinguisher) (μ ν ξ : Option Str → ℝ) :
    advantage D μ ξ ≤ advantage D μ ν + advantage D ν ξ :=
  abs_sub_le _ _ _

/-- When replacing the compiled target by the original target, the sample-or-reject ideal
changes by exactly the acceptance mass times the target sampling error. -/
theorem tvDist_resampledDist_change_target (C C' : TargetCircuit) (μ : Option Str → ℝ) :
    tvDist (resampledDist C' μ) (resampledDist C μ) =
      |1 - μ none| * tvDist C'.pushSome C.pushSome := by
  have hPoint : (fun z => |resampledDist C' μ z - resampledDist C μ z|) =
      fun z => |1 - μ none| * |C'.pushSome z - C.pushSome z| := by
    funext z
    cases z <;> simp [resampledDist, TargetCircuit.pushSome, ← mul_sub, abs_mul]
  rw [tvDist, hPoint, tsum_mul_left, tvDist]
  ring

/-- Changing from the compiled ideal law to the original ideal law contributes at most
the target's compilation error to distinguishing advantage. -/
theorem advantage_change_target_le (D : QDistinguisher) (C C' : TargetCircuit)
    (μ : Option Str → ℝ) (hReject : μ none ∈ Set.Icc 0 1) :
    advantage D μ (resampledDist C μ) ≤
      advantage D μ (resampledDist C' μ) + tvDist C'.pushSome C.pushSome := by
  refine (advantage_triangle D μ (resampledDist C' μ) (resampledDist C μ)).trans ?_
  apply add_le_add le_rfl
  refine (advantage_le_tvDist D (resampledDist_hasSum C' μ) (resampledDist_hasSum C μ)).trans ?_
  rw [tvDist_resampledDist_change_target, abs_of_nonneg (sub_nonneg.mpr hReject.2)]
  exact mul_le_of_le_one_left (by unfold tvDist; positivity) (by linarith [hReject.1])

/-- Finite-precision randomness contributes at most twice its output TV error to soundness,
because it changes both the real distribution and the acceptance-dependent ideal experiment. -/
theorem advantage_approximate_output_le (D : QDistinguisher) (C : TargetCircuit)
    {μ ν : Option Str → ℝ} (hμ : HasSum μ 1) (hν : HasSum ν 1) :
    advantage D μ (resampledDist C μ) ≤
      advantage D ν (resampledDist C ν) + 2 * tvDist μ ν := by
  let Iμ := resampledDist C μ
  let Iν := resampledDist C ν
  have hReal : advantage D μ ν ≤ tvDist μ ν := advantage_le_tvDist D hμ hν
  have hIdeal : advantage D Iν Iμ ≤ tvDist μ ν := by
    refine (advantage_le_tvDist D (resampledDist_hasSum C ν) (resampledDist_hasSum C μ)).trans ?_
    rw [tvDist_resampledDist_eq_reject_difference, abs_sub_comm]
    exact abs_reject_sub_le_tvDist hμ hν
  calc
    _ ≤ advantage D μ ν + (advantage D ν Iν + advantage D Iν Iμ) :=
      (advantage_triangle D μ ν Iμ).trans (add_le_add le_rfl (advantage_triangle D ν Iν Iμ))
    _ ≤ _ := by linarith only [hReal, hIdeal]

/-- Transfer soundness from an exact-randomness experiment to the implemented verifier. -/
theorem advantage_approximate_protocol_le
    (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    {ν : Option Str → ℝ} (hν : HasSum ν 1) :
    advantage D (outDist V P lam C) (idealDist V P lam C) ≤
      advantage D ν (resampledDist C ν) + 2 * tvDist (outDist V P lam C) ν := by
  rw [idealDist_eq_resampledDist]
  exact advantage_approximate_output_le D C (outDist_hasSum V P lam C) hν

/-- Transfer correctness from the exact-randomness output to the implemented output. -/
theorem tvDist_approximate_output_le (C : TargetCircuit)
    {μ ν : Option Str → ℝ} (hμ : Summable μ) (hν : Summable ν) :
    tvDist μ C.pushSome ≤ tvDist μ ν + tvDist ν C.pushSome := by
  have hQ := C.pushSome_hasSum.summable
  have hLeft := (hμ.sub hν).abs
  have hRight := (hν.sub hQ).abs
  unfold tvDist
  rw [← mul_add, ← hLeft.tsum_add hRight]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (hμ.sub hQ).abs.tsum_le_tsum
    (fun z => abs_sub_le (μ z) (ν z) (C.pushSome z)) (hLeft.add hRight)

/-- The exact-randomness analysis may use the compiled target. When passing to the
implemented protocol and the original target, soundness pays twice the implementation TV
error and once the compilation TV error. -/
theorem advantage_implementation_and_compilation_le (D : QDistinguisher)
    (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C C' : TargetCircuit)
    {ν : Option Str → ℝ} (hν : HasSum ν 1) :
    advantage D (outDist V P lam C) (idealDist V P lam C) ≤
      advantage D ν (resampledDist C' ν) + 2 * tvDist (outDist V P lam C) ν +
        tvDist C'.pushSome C.pushSome := by
  let μ := outDist V P lam C
  have hReject : μ none ∈ Set.Icc 0 1 := by
    refine ⟨outDist_nonneg V P lam C none, ?_⟩
    change outDist V P lam C none ≤ 1
    linarith [(acceptProb_bounds V P lam C).1, acceptProb_add_reject V P lam C]
  rw [idealDist_eq_resampledDist]
  exact (advantage_change_target_le D C C' μ hReject).trans
    (add_le_add (advantage_approximate_output_le D C' (outDist_hasSum V P lam C) hν) le_rfl)

/-- In the honest case the two approximation errors enter the target TV bound additively. -/
theorem tvDist_implementation_and_compilation_le (C C' : TargetCircuit)
    {μ ν : Option Str → ℝ} (hμ : Summable μ) (hν : Summable ν) :
    tvDist μ C.pushSome ≤ tvDist μ ν + tvDist ν C'.pushSome + tvDist C'.pushSome C.pushSome := by
  exact (tvDist_approximate_output_le C hμ C'.pushSome_hasSum.summable).trans
    (add_le_add (tvDist_approximate_output_le C' hμ hν) le_rfl)

end QSampVerif
