import Theorems.Lem_QSampVerif_SimulationError
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace QSampVerif

/-- A permutation rank using mixed radices. The outer digit chooses the image of zero;
the remaining digits encode the permutation on the remaining elements after the swap. -/
def permutationRank : (n : ℕ) → Equiv.Perm (Fin n) ≃ Fin n.factorial
  | 0 => by
    change Equiv.Perm (Fin 0) ≃ Fin 1
    exact
      { toFun := fun _ => 0
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
  | n + 1 => Equiv.Perm.decomposeFin.trans
      ((Equiv.prodCongr (Equiv.refl _) (permutationRank n)).trans
        (finProdFinEquiv.trans (finCongr (Nat.factorial_succ n).symm)))

/-- Use a fixed fair-bit ticket to sample a permutation. `extra` counts the bits beyond the
ceiling base-two logarithm of the number of permutations. -/
def approximateShuffle (n extra : ℕ) (i : Fin (2 ^ (Nat.clog 2 n.factorial + extra))) :
    Equiv.Perm (Fin n) :=
  haveI : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  (permutationRank n).symm (residueTicket i)

private theorem ticketLaw_equiv {α : Type*} [Fintype α] [DecidableEq α]
    {n k : ℕ} [NeZero n] (rank : α ≃ Fin n) :
    finiteTvDist (fun x : α => (Fintype.card {i : Fin (2 ^ k) // rank.symm (residueTicket i) = x} : ℝ) /
      (2 ^ k : ℕ)) (fun _ => 1 / n) ≤ (n : ℝ) / (2 * 2 ^ k) := by
  have hCard (j : Fin n) : Fintype.card {i : Fin (2 ^ k) // rank.symm (residueTicket i) = rank.symm j} =
      Fintype.card {i : Fin (2 ^ k) // residueTicket i = j} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ : Fin (2 ^ k) => rank.symm.apply_eq_iff_eq)
  unfold finiteTvDist
  rw [← rank.symm.sum_comp]
  simp_rw [hCard]
  exact residueTicket_totalVariation_le k n

private theorem ticket_precision {n extra : ℕ} :
    (n : ℝ) / (2 * 2 ^ (Nat.clog 2 n + extra)) ≤ (2 ^ (extra + 1) : ℝ)⁻¹ := by
  have hn : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide) n
  calc
    _ ≤ (2 : ℝ) ^ Nat.clog 2 n / (2 * 2 ^ (Nat.clog 2 n + extra)) :=
      div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by rw [pow_add, pow_succ]; field_simp

/-- The fixed-bit implementation of the secret shuffle in Protocol 14.1 is within
`2^(-extra-1)` total variation of an exact uniform shuffle. -/
theorem approximateShuffle_tv_le (n extra : ℕ) :
    finiteTvDist (fun π : Equiv.Perm (Fin n) =>
      (Fintype.card {i : Fin (2 ^ (Nat.clog 2 n.factorial + extra)) // approximateShuffle n extra i = π} : ℝ) /
        (2 ^ (Nat.clog 2 n.factorial + extra) : ℕ)) (fun _ => 1 / (n.factorial : ℝ)) ≤
      (2 ^ (extra + 1) : ℝ)⁻¹ := by
  have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  exact (ticketLaw_equiv (k := Nat.clog 2 n.factorial + extra) (permutationRank n)).trans ticket_precision

/-- Count selected entries of a binary word, starting at its first coordinate. -/
def selectionCount : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w => (if w 0 then 1 else 0) + selectionCount n (Fin.tail w)

theorem selectionCount_eq_card (n : ℕ) (w : Fin n → Bool) :
    selectionCount n w = (Finset.univ.filter fun i => w i).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp [selectionCount]
  | succ n ih =>
    rw [selectionCount, ih, Fin.sum_univ_succ]
    rfl

/-- A subset of `Fin n` of fixed size `k`, represented by its membership bits. -/
abbrev FixedSelection (n k : ℕ) := {w : Fin n → Bool // selectionCount n w = k}

private theorem selectionCount_zero (n : ℕ) (w : Fin n → Bool) (h : selectionCount n w = 0) :
    w = fun _ => false := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [selectionCount] at h
    have hHead : w 0 = false := by
      apply Bool.eq_false_of_not_eq_true
      intro hw
      simp [hw] at h
    have hTail : Fin.tail w = fun _ => false := ih _ (by simpa [hHead] using h)
    rw [← Fin.cons_self_tail w, hHead, hTail]
    exact funext (Fin.cases rfl fun _ => rfl)

private theorem selectionCount_empty (n : ℕ) : selectionCount n (fun _ => false) = 0 := by
  rw [selectionCount_eq_card]
  simp

private def splitSelection (n k : ℕ) : FixedSelection (n + 1) (k + 1) ≃
    FixedSelection n k ⊕ FixedSelection n (k + 1) where
  toFun w :=
    if h : w.val 0 = true then
      .inl ⟨Fin.tail w.val, by
        have hw := w.property
        simp only [selectionCount, h, if_true] at hw
        omega⟩
    else
      .inr ⟨Fin.tail w.val, by simpa [selectionCount, Bool.eq_false_of_not_eq_true h] using w.property⟩
  invFun
    | .inl w => ⟨Fin.cons true w.val, by simp [selectionCount, w.property, Nat.add_comm]⟩
    | .inr w => ⟨Fin.cons false w.val, by simp [selectionCount, w.property]⟩
  left_inv w := by
    dsimp
    by_cases h : w.val 0 = true
    · simp only [dif_pos h]
      apply Subtype.ext
      exact (congrArg (fun bit => Fin.cons bit (Fin.tail w.val)) h.symm).trans (Fin.cons_self_tail _)
    · simp only [dif_neg h]
      apply Subtype.ext
      exact (congrArg (fun bit => Fin.cons bit (Fin.tail w.val))
        (Bool.eq_false_of_not_eq_true h).symm).trans (Fin.cons_self_tail _)
  right_inv w := by
    cases w <;> simp

/-- Binomial ranking records whether the first element is present, then ranks the tail. -/
def selectionRank : (n k : ℕ) → FixedSelection n k ≃ Fin (n.choose k)
  | n, 0 => by
    rw [Nat.choose_zero_right]
    exact
      { toFun := fun _ => 0
        invFun := fun _ => ⟨fun _ => false, selectionCount_empty n⟩
        left_inv := fun w => Subtype.ext (selectionCount_zero n w.val w.property).symm
        right_inv := fun _ => Subsingleton.elim _ _ }
  | 0, k + 1 => by
    rw [Nat.choose_zero_succ]
    exact
      { toFun := fun w => False.elim (Nat.succ_ne_zero k w.property.symm)
        invFun := Fin.elim0
        left_inv := fun w => False.elim (Nat.succ_ne_zero k w.property.symm)
        right_inv := fun i => Fin.elim0 i }
  | n + 1, k + 1 => (splitSelection n k).trans
      ((Equiv.sumCongr (selectionRank n k) (selectionRank n (k + 1))).trans
        (finSumFinEquiv.trans (finCongr (Nat.choose_succ_succ n k).symm)))

/-- Sample a fixed-size subset from a fair-bit ticket by unranking its residue. -/
def approximateSelection (n k extra : ℕ) (hk : k ≤ n)
    (i : Fin (2 ^ (Nat.clog 2 (n.choose k) + extra))) : FixedSelection n k :=
  haveI : NeZero (n.choose k) := ⟨(Nat.choose_pos hk).ne'⟩
  (selectionRank n k).symm (residueTicket i)

/-- The secret trap-set draw, with `k = n / 2`, is a special case of this fixed-bit sampler
and its total variation estimate. -/
theorem approximateSelection_tv_le (n k extra : ℕ) (hk : k ≤ n) :
    finiteTvDist (fun w : FixedSelection n k =>
      (Fintype.card {i : Fin (2 ^ (Nat.clog 2 (n.choose k) + extra)) // approximateSelection n k extra hk i = w} : ℝ) /
        (2 ^ (Nat.clog 2 (n.choose k) + extra) : ℕ)) (fun _ => 1 / (n.choose k : ℝ)) ≤
      (2 ^ (extra + 1) : ℝ)⁻¹ := by
  have : NeZero (n.choose k) := ⟨(Nat.choose_pos hk).ne'⟩
  exact (ticketLaw_equiv (k := Nat.clog 2 (n.choose k) + extra) (selectionRank n k)).trans ticket_precision

end QSampVerif
