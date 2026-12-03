import Theorems.Lem_QSampVerif_SourceConditioning

set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

/-- Probability of the fixed prefix event in one independent simulation. -/
noncomputable def prefixEventMass {I : Type*} [Fintype I] (p : I → ℝ) (accept : I → Bool) : ℝ :=
  ∑ i, if accept i then p i else 0

private noncomputable def prefixEventTotal {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) : V :=
  ∑ i, if accept i then p i • state i else 0

/-- Exact conditional output of one simulation, averaged over all records sharing the event. -/
noncomputable def prefixConditionalState {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) : V :=
  (prefixEventMass p accept)⁻¹ • prefixEventTotal p accept state

/-- Run independent copies until the first accepted record, with a fixed fallback
if every copy is rejected. Only the selected output is retained. -/
noncomputable def prefixRetryState {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) (fallback : V) : ℕ → V
  | 0 => fallback
  | r + 1 => prefixEventTotal p accept state +
      (∑ i, if accept i then 0 else p i) • prefixRetryState p accept state fallback r

/-- Bounded repetition gives the exact conditional state weighted by the probability
of at least one accepted prefix. This holds for mixed states and classical records. -/
theorem prefixRetryState_eq_mixture {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) (fallback : V)
    (hNorm : ∑ i, p i = 1) (hEvent : prefixEventMass p accept ≠ 0) (r : ℕ) :
    let u := (1 - prefixEventMass p accept) ^ r
    prefixRetryState p accept state fallback r =
      (1 - u) • prefixConditionalState p accept state + u • fallback := by
  let s := prefixEventMass p accept
  let ξ := prefixConditionalState p accept state
  have hPart : prefixEventMass p accept + (∑ i, if accept i then 0 else p i) = 1 := by
    rw [prefixEventMass, ← Finset.sum_add_distrib, ← hNorm]
    exact Finset.sum_congr rfl (fun i _ => by cases accept i <;> simp)
  have hReject : (∑ i, if accept i then 0 else p i) = 1 - s := by dsimp only [s]; linarith
  have hKeep : prefixEventTotal p accept state = s • ξ := by
    exact (smul_inv_smul₀ hEvent _).symm
  change prefixRetryState p accept state fallback r =
    (1 - (1 - s) ^ r) • ξ + (1 - s) ^ r • fallback
  induction r with
  | zero => simp [prefixRetryState]
  | succ r ih =>
    simp only [prefixRetryState, hReject, hKeep, ih, smul_add, smul_smul, ← add_assoc, ← add_smul]
    have hHead : s + (1 - s) * (1 - (1 - s)^r) = 1 - (1 - s) ^ (r + 1) := by
      rw [pow_succ]
      ring
    have hTail : (1 - s) * (1 - s) ^ r = (1 - s) ^ (r + 1) := by
      rw [pow_succ, mul_comm]
    rw [hHead, hTail]

private theorem prefixConditionalState_effect {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) (effect : V →ₗ[ℝ] ℝ)
    (hp : ∀ i, 0 ≤ p i) (hEvent : 0 < prefixEventMass p accept)
    (hEffect : ∀ i, 0 ≤ effect (state i) ∧ effect (state i) ≤ 1) :
    0 ≤ effect (prefixConditionalState p accept state) ∧ effect (prefixConditionalState p accept state) ≤ 1 := by
  have ht (i : I) : effect (if accept i then p i • state i else 0) =
      if accept i then p i * effect (state i) else 0 := by
    cases accept i <;> simp
  have hSum : 0 ≤ (∑ i, if accept i then p i * effect (state i) else 0) ∧
      (∑ i, if accept i then p i * effect (state i) else 0) ≤ prefixEventMass p accept := by
    constructor
    · apply Finset.sum_nonneg
      intro i _
      by_cases h : accept i
      · simp only [h, if_true]
        exact mul_nonneg (hp i) (hEffect i).1
      · simp [h]
    · unfold prefixEventMass
      apply Finset.sum_le_sum
      intro i _
      by_cases h : accept i
      · simp only [h, if_true]
        exact (mul_le_mul_of_nonneg_left (hEffect i).2 (hp i)).trans_eq (mul_one _)
      · simp [h]
  simp only [prefixConditionalState, prefixEventTotal, map_smul, map_sum, smul_eq_mul, ht]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hEvent.le) hSum.1
  · simpa only [inv_mul_cancel₀ hEvent.ne'] using mul_le_mul_of_nonneg_left hSum.2 (inv_nonneg.mpr hEvent.le)

theorem prefixRetryState_effect_error {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) (fallback : V)
    (effect : V →ₗ[ℝ] ℝ) (hp : ∀ i, 0 ≤ p i) (hNorm : ∑ i, p i = 1)
    (hEffect : ∀ i, 0 ≤ effect (state i) ∧ effect (state i) ≤ 1)
    (hFallback : 0 ≤ effect fallback ∧ effect fallback ≤ 1)
    (γ ζ : ℝ) (r : ℕ) (hγ : 0 < γ) (hγp : γ ≤ prefixEventMass p accept)
    (hζ : 0 < ζ) (hRepeats : Real.log (1 / ζ) / γ ≤ r) :
    |effect (prefixRetryState p accept state fallback r) -
      effect (prefixConditionalState p accept state)| ≤ ζ := by
  let s := prefixEventMass p accept
  let ξ := prefixConditionalState p accept state
  let u := (1 - s) ^ r
  have hs : 0 < s := hγ.trans_le hγp
  have hs₁ : s ≤ 1 := by
    rw [← hNorm]
    exact Finset.sum_le_sum (fun i _ => by split; exact le_rfl; exact hp i)
  have hu : 0 ≤ u := pow_nonneg (sub_nonneg.mpr hs₁) _
  have hSmall : u ≤ ζ := source_repetition_failure s γ ζ r hγ hs₁ hγp hζ hRepeats
  have hExact := prefixConditionalState_effect p accept state effect hp hs hEffect
  have hRange : |effect fallback - effect ξ| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [hFallback.1, hExact.2], by linarith [hFallback.2, hExact.1]⟩
  rw [prefixRetryState_eq_mixture p accept state fallback hNorm hs.ne']
  change |effect ((1 - u) • ξ + u • fallback) - effect ξ| ≤ ζ
  simp only [map_add, map_smul, smul_eq_mul]
  have hDiff : (1 - u) * effect ξ + u * effect fallback - effect ξ =
      u * (effect fallback - effect ξ) := by ring
  rw [hDiff, abs_mul, abs_of_nonneg hu]
  exact (mul_le_mul_of_nonneg_left hRange hu).trans_eq (mul_one _) |>.trans hSmall

/-- Carry the approximate score and bad-projection rates from a prepared state
back to the exact conditioned input, with an independent mark of probability `r`. -/
theorem source_conditional_rate_bounds
    (active : Bool) (w preparedW bad preparedBad ω C η ηHN ζ r : ℝ)
    (hC : 0 ≤ C) (hζ : 0 ≤ ζ) (hr : 0 ≤ r)
    (hSlack : max η (C * η) ≤ ηHN)
    (hScore : preparedW ≤ ω + η) (hFailure : preparedBad ≤ C * (ω - preparedW) + ηHN)
    (hW : |w - preparedW| ≤ ζ) (hBad : |bad - preparedBad| ≤ ζ) :
    let ε := ηHN + (1 + C) * ζ
    let pB := if active then r * bad else 0
    w ≤ ω + ε ∧ pB ≤ r * C * (ω - w) + r * ε := by
  have hηHN : η ≤ ηHN := (le_max_left _ _).trans hSlack
  have hCη : C * η ≤ ηHN := (le_max_right _ _).trans hSlack
  have hWUpper := (abs_le.mp hW).2
  let ε := ηHN + (1 + C) * ζ
  change w ≤ ω + ε ∧ (if active then r * bad else 0) ≤ r * C * (ω - w) + r * ε
  refine ⟨by dsimp only [ε]; nlinarith [mul_nonneg hC hζ], ?_⟩
  have hForm : r * C * (ω - w) + r * ε = r * (C * (ω - w) + ε) := by ring
  rw [hForm]
  cases active
  · simp only [Bool.false_eq_true, if_false]
    apply mul_nonneg hr
    have hGap := mul_le_mul_of_nonneg_left (show w - ω ≤ η + ζ by linarith) hC
    dsimp only [ε]
    nlinarith
  · simp only [if_true]
    apply mul_le_mul_of_nonneg_left _ hr
    have hGap := mul_le_mul_of_nonneg_left (show w - preparedW ≤ ζ by linarith) hC
    have hBadUpper := (abs_le.mp hBad).2
    dsimp only [ε]
    nlinarith

end QSampVerif
