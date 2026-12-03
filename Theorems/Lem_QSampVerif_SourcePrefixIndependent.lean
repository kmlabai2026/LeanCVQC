import Theorems.Lem_QSampVerif_SourcePrefixRepetition

set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

/-- Retain the first accepted state's payload in an ordered list of independently
drawn prefix records. A zero-length list retains the fallback. -/
def prefixFirstState {I V : Type*} (accept : I → Bool) (state : I → V) (fallback : V) :
    (r : ℕ) → (Fin r → I) → V
  | 0, _ => fallback
  | r + 1, word => if accept (word 0) then state (word 0)
      else prefixFirstState accept state fallback r (Fin.tail word)

theorem prefixFirstState_first {I V : Type*} (accept : I → Bool) (state : I → V) (fallback : V)
    (r : ℕ) (word : Fin r → I) (i : Fin r) (hAccept : accept (word i) = true)
    (hFirst : ∀ j : Fin r, j.val < i.val → accept (word j) = false) :
    prefixFirstState accept state fallback r word = state (word i) := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases (motive := fun i => accept (word i) = true →
      (∀ j : Fin (r + 1), j.val < i.val → accept (word j) = false) →
      prefixFirstState accept state fallback (r + 1) word = state (word i)) ?_ ?_ i hAccept hFirst
    · intro h _
      simp [prefixFirstState, h]
    · intro j h hPrev
      have hz := hPrev 0 (by change 0 < j.val + 1; omega)
      simp only [prefixFirstState, hz, Bool.false_eq_true, if_false]
      exact ih (Fin.tail word) j h (fun a ha => hPrev a.succ (by simpa using ha))

theorem prefixFirstState_fallback {I V : Type*} (accept : I → Bool) (state : I → V) (fallback : V)
    (r : ℕ) (word : Fin r → I) (hNone : ∀ j, accept (word j) = false) :
    prefixFirstState accept state fallback r word = fallback := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [prefixFirstState, hNone, Bool.false_eq_true, if_false]
    exact ih (Fin.tail word) (fun j => hNone j.succ)

/-- The composed finite experiment with independent prefix copies has exactly
the retained-state recurrence, on any linear state representation. -/
theorem prefixRetryState_eq_iid {I V : Type*} [Fintype I] [AddCommMonoid V] [Module ℝ V]
    (p : I → ℝ) (accept : I → Bool) (state : I → V) (fallback : V)
    (hNorm : ∑ i, p i = 1) (r : ℕ) :
    (∑ word : Fin r → I, (∏ j, p (word j)) • prefixFirstState accept state fallback r word) =
      prefixRetryState p accept state fallback r := by
  classical
  induction r with
  | zero =>
    simp [prefixFirstState, prefixRetryState]
  | succ r ih =>
    have hTotal : (∑ word : Fin r → I, ∏ j, p (word j)) = 1 := by
      rw [← Fintype.prod_sum]
      simp only [hNorm, Finset.prod_const_one]
    have hFactor :
        (∑ word : Fin (r + 1) → I, (∏ j, p (word j)) • prefixFirstState accept state fallback (r + 1) word) =
          ∑ i : I, ∑ tail : Fin r → I, (p i * ∏ j, p (tail j)) •
            (if accept i then state i else prefixFirstState accept state fallback r tail) := by
      let split : (Fin (r + 1) → I) ≃ I × (Fin r → I) :=
        ⟨fun w => (w 0, Fin.tail w), fun u => Fin.cons u.1 u.2,
          Fin.cons_self_tail, fun u => by simp⟩
      let f (pair : I × (Fin r → I)) : V := (p pair.1 * ∏ j, p (pair.2 j)) •
        (if accept pair.1 then state pair.1 else prefixFirstState accept state fallback r pair.2)
      calc
        _ = ∑ pair, f pair := Fintype.sum_equiv split _ _ (fun word => by
          rw [Fin.prod_univ_succ]
          rfl)
        _ = _ := Fintype.sum_prod_type f
    have hHead (i : I) :
        (∑ tail : Fin r → I, (p i * ∏ j, p (tail j)) •
          (if accept i then state i else prefixFirstState accept state fallback r tail)) =
          (if accept i then p i • state i else 0) +
            (if accept i then 0 else p i) • prefixRetryState p accept state fallback r := by
      simp only [mul_smul, ← Finset.smul_sum]
      by_cases h : accept i
      · simp only [h, if_true, zero_smul, add_zero]
        rw [← Finset.sum_smul, hTotal, one_smul]
      · simp only [h, Bool.false_eq_true, if_false, zero_add]
        rw [ih]
    rw [hFactor]
    simp only [hHead, Finset.sum_add_distrib, ← Finset.sum_smul]
    rfl


/-- Bounded repetition count for a common prefix event. -/
noncomputable def sourceRepeatCount (γ ζ : ℝ) : ℕ := ⌈Real.log (1 / ζ) / γ⌉₊

theorem sourceRepeatCount_sufficient (γ ζ : ℝ) : Real.log (1 / ζ) / γ ≤ sourceRepeatCount γ ζ :=
  Nat.le_ceil _

/-- Exponentially rare conditioning with exponentially small fallback uses
at most an exponential number of independent prefix copies on the same scale. -/
theorem sourceRepeatCount_le_exp (eventExponent lossExponent t : ℝ)
    (hEvent : 0 ≤ eventExponent) (hLoss : 0 ≤ lossExponent) (ht : 0 ≤ t) :
    (sourceRepeatCount (Real.exp (-(eventExponent * t))) (Real.exp (-(lossExponent * t))) : ℝ) ≤
      Real.exp ((eventExponent + lossExponent) * t) := by
  have hRatio : Real.log (1 / Real.exp (-(lossExponent * t))) / Real.exp (-(eventExponent * t)) =
      (lossExponent * t) * Real.exp (eventExponent * t) := by
    simp only [div_eq_mul_inv, ← Real.exp_neg, neg_neg, one_mul, Real.log_exp]
  have hNonneg : 0 ≤ (lossExponent * t) * Real.exp (eventExponent * t) := by positivity
  have hOne : 1 ≤ Real.exp (eventExponent * t) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  unfold sourceRepeatCount
  rw [hRatio]
  calc
    _ ≤ (lossExponent * t) * Real.exp (eventExponent * t) + 1 :=
      (Nat.ceil_lt_add_one hNonneg).le
    _ ≤ (lossExponent * t + 1) * Real.exp (eventExponent * t) := by linarith only [hOne]
    _ ≤ Real.exp (lossExponent * t) * Real.exp (eventExponent * t) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end QSampVerif
