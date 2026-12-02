import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace QSampVerif

/-- Assign equally likely tickets cyclically to the `n` outcomes. With `k` fair bits the
number of tickets is `2^k`. -/
def residueTicket {tickets n : ℕ} [NeZero n] (i : Fin tickets) : Fin n :=
  ⟨i.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

private theorem block_index_lt {a n j : ℕ} (hj : j < n) (k : ℕ) :
    n * k + j < a ↔ k < a / n + if j < a % n then 1 else 0 := by
  have ha := Nat.div_add_mod a n
  by_cases h : k < a / n
  · have hBlocks := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hBlocks
    constructor
    · intro _
      exact h.trans_le (Nat.le_add_right _ _)
    · intro _
      omega
  by_cases he : k = a / n
  · rw [he]
    split <;> omega
  · have hk : (a / n).succ ≤ k := by omega
    have hBlocks := Nat.mul_le_mul_left n hk
    rw [Nat.mul_succ] at hBlocks
    have hr : a % n < n := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
    split <;> omega

/-- Each residue receives one ticket per whole block, plus one from the tail exactly when its
index is smaller than the remainder. -/
theorem card_residueTicket {a n : ℕ} [NeZero n] (j : Fin n) :
    Fintype.card {i : Fin a // residueTicket i = j} = a / n + if j.val < a % n then 1 else 0 := by
  let t := a / n + if j.val < a % n then 1 else 0
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hDecomp (i : {i : Fin a // residueTicket i = j}) :
      n * (i.val.val / n) + j.val = i.val.val := by
    have hResidue := congrArg Fin.val i.property
    change i.val.val % n = j.val at hResidue
    rw [← hResidue, Nat.div_add_mod]
  let e : {i : Fin a // residueTicket i = j} ≃ Fin t :=
    { toFun := fun i => ⟨i.val.val / n, (block_index_lt j.isLt _).mp
        (by rw [hDecomp i]; exact i.val.isLt)⟩
      invFun := fun k => ⟨⟨n * k.val + j.val, (block_index_lt j.isLt _).mpr k.isLt⟩,
        Fin.ext (by simp [residueTicket, Nat.mod_eq_of_lt j.isLt])⟩
      left_inv := fun i => Subtype.ext (Fin.ext (hDecomp i))
      right_inv := fun k => Fin.ext (by simp [Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt]) }
  simpa [t] using Fintype.card_congr e

private theorem residue_probability_error {a n : ℕ} [NeZero n] (ha : 0 < a) (j : Fin n) :
    |(Fintype.card {i : Fin a // residueTicket i = j} : ℝ) / a - 1 / n| ≤ 1 / a := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hDecomp : (n : ℝ) * ((a / n : ℕ) : ℝ) + (a % n : ℕ) = a := by
    exact_mod_cast Nat.div_add_mod a n
  have hRem : ((a % n : ℕ) : ℝ) < n := by exact_mod_cast Nat.mod_lt a hn
  have hFloorLo : ((a / n : ℕ) : ℝ) ≤ (a : ℝ) / n := Nat.cast_div_le
  have hFloorHi : (a : ℝ) / n < ((a / n : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hnR).mpr
    linarith only [hDecomp, hRem]
  rw [show (Fintype.card {i : Fin a // residueTicket i = j} : ℝ) / a - 1 / n =
    ((Fintype.card {i : Fin a // residueTicket i = j} : ℝ) - (a : ℝ) / n) / a by
      field_simp, abs_div, abs_of_pos haR]
  apply div_le_div_of_nonneg_right _ haR.le
  rw [card_residueTicket]
  split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Using `k` fair bits and reducing their ticket number modulo `n` approximates the uniform
distribution on `n` outcomes in total variation by at most `n / (2 · 2^k)`. -/
theorem residueTicket_totalVariation_le (k n : ℕ) [NeZero n] :
    (1 / 2 : ℝ) * (∑ j : Fin n,
      |(Fintype.card {i : Fin (2 ^ k) // residueTicket i = j} : ℝ) / (2 ^ k : ℕ) - 1 / n|) ≤
      (n : ℝ) / (2 * 2 ^ k) := by
  have hPos : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin n, (1 / ((2 ^ k : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => residue_probability_error hPos j
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_pow, div_eq_mul_inv, mul_comm, mul_left_comm]

end QSampVerif
