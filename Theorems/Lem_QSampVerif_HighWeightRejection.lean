import Mathlib

set_option autoImplicit false

namespace QSampVerif

private theorem choose_half_bound (n m : ℕ) :
    (n.choose m : ℝ) ≤ (1 / 2 : ℝ) ^ m * ((2 * n).choose m : ℕ) := by
  have hNat : 2 ^ m * n.descFactorial m ≤ (2 * n).descFactorial m := by
    have hPow : (2 : ℕ) ^ m = ∏ _i ∈ Finset.range m, 2 := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      hPow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i _
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hNat
  have hReal : (2 : ℝ) ^ m * ((m.factorial : ℝ) * n.choose m) ≤
      (m.factorial : ℝ) * (2 * n).choose m := by exact_mod_cast hNat
  have hFactorial : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hChoose : (2 : ℝ) ^ m * n.choose m ≤ ((2 * n).choose m : ℕ) := by
    apply (mul_le_mul_iff_right₀ hFactorial).mp
    simpa [mul_left_comm, mul_assoc] using hReal
  rw [one_div, inv_pow, inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hChoose)

/-- A uniformly chosen half of `U` contains a fixed subset `A` with probability at most
`2^(-|A|)`. This bounds the probability that every detectable attacked copy is real. -/
theorem uniform_half_contains_le {V : Type*} [DecidableEq V] (U A : Finset V) (n : ℕ)
    (hU : U.card = 2 * n) (hA : A ⊆ U) :
    (((U.powersetCard n).filter (A ⊆ ·)).card : ℝ) / (U.powersetCard n).card ≤
      (1 / 2 : ℝ) ^ A.card := by
  by_cases hm : A.card ≤ n
  · rw [Finset.card_filter_powersetCard_subset A U n hA hm, Finset.card_powersetCard, hU]
    have hm' : A.card ≤ 2 * n := by omega
    have hn : n ≤ 2 * n := by omega
    have hIdentity : ((2 * n).choose n : ℝ) * (n.choose A.card : ℝ) =
        ((2 * n).choose A.card : ℝ) * ((2 * n - A.card).choose (n - A.card) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := 2 * n) hm
    have hM : (0 : ℝ) < (2 * n).choose A.card := by exact_mod_cast Nat.choose_pos hm'
    have hN : (0 : ℝ) < (2 * n).choose n := by exact_mod_cast Nat.choose_pos hn
    have hRatio : (((2 * n - A.card).choose (n - A.card) : ℝ) / (2 * n).choose n) =
        ((n.choose A.card : ℝ) / (2 * n).choose A.card) := by
      apply (div_eq_div_iff hN.ne' hM.ne').mpr
      simpa [mul_comm] using hIdentity.symm
    rw [hRatio]
    exact (div_le_iff₀ hM).mpr (choose_half_bound n A.card)
  · have hEmpty : (U.powersetCard n).filter (A ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hSize, hSub⟩ := Finset.mem_filter.mp hS
      exact hm ((Finset.card_le_card hSub).trans_eq (Finset.mem_powersetCard.mp hSize).2)
    simp only [hEmpty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private theorem powerset_weight_sum {V : Type*} [DecidableEq V] (A : Finset V) (a : ℝ) :
    (∑ S ∈ A.powerset, a ^ S.card) = (1 + a) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert v A hNotMem ih =>
    rw [Finset.sum_powerset_insert hNotMem, Finset.card_insert_of_notMem hNotMem]
    have hInsert (S : Finset V) (hS : S ∈ A.powerset) : a ^ (insert v S).card = a * a ^ S.card := by
      rw [Finset.card_insert_of_notMem (fun hv => hNotMem ((Finset.mem_powerset.mp hS) hv)), pow_succ']
    rw [Finset.sum_congr rfl hInsert, ← Finset.mul_sum, ih, pow_succ']
    ring

/-- In the cut-and-choose counting experiment, `A` is the fixed set of attacked copies.
Presampling independent detectable colors makes their detectable subset uniform in `A.powerset`.
Acceptance requires that every detectable copy lie in the real half, giving the stronger
`(3/4)^|A|` estimate before the paper's exponential relaxation. -/
theorem cutAndChoose_accept_le {V : Type*} [DecidableEq V] (U A : Finset V) (n : ℕ)
    (hU : U.card = 2 * n) (hA : A ⊆ U) :
    (1 / 2 : ℝ) ^ A.card * (∑ S ∈ A.powerset,
      (((U.powersetCard n).filter (S ⊆ ·)).card : ℝ) / (U.powersetCard n).card) ≤
      (3 / 4 : ℝ) ^ A.card := by
  calc
    _ ≤ (1 / 2 : ℝ) ^ A.card * ∑ S ∈ A.powerset, (1 / 2 : ℝ) ^ S.card := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun S hS => uniform_half_contains_le U S n hU
        ((Finset.mem_powerset.mp hS).trans hA)
    _ = _ := by rw [powerset_weight_sum, ← mul_pow]; norm_num

/-- The counting model for a fixed high-weight Pauli history gives the rejection estimate in
Section 6. The detectable color at each attacked copy may be chosen as either color that
forces rejection. If both colors reject, designating just one only enlarges acceptance. -/
theorem cutAndChoose_highWeight_accept_le {V : Type*} [DecidableEq V] (U A : Finset V)
    (n : ℕ) (h : ℝ) (hh : h ≤ A.card) (hU : U.card = 2 * n) (hA : A ⊆ U) :
    (1 / 2 : ℝ) ^ A.card * (∑ S ∈ A.powerset,
      (((U.powersetCard n).filter (S ⊆ ·)).card : ℝ) / (U.powersetCard n).card) ≤
      2 * Real.exp (-h / 16) := by
  have hBase : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  calc
    _ ≤ (3 / 4 : ℝ) ^ A.card := cutAndChoose_accept_le U A n hU hA
    _ ≤ Real.exp (-(1 / 4)) ^ A.card := pow_le_pow_left₀ (by norm_num) hBase _
    _ = Real.exp (-(A.card : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-h / 16) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) A.card])
    _ ≤ _ := by linarith [Real.exp_pos (-h / 16)]

end QSampVerif
