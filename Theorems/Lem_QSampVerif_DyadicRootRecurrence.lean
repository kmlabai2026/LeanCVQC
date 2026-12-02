import Theorems.Lem_QSampVerif_DyadicTickets

set_option autoImplicit false

namespace QSampVerif.DyadicTickets

/-- The integer square-root prefix and its remainder. -/
structure RootState where
  root : ℕ
  remainder : ℕ

namespace RootState

/-- Search for the next root bit when the radicand is multiplied by four.
One subtraction with incoming borrow computes `remainder - root - 1`.
If it succeeds, the new remainder ends in the two bits `11`. Otherwise
the old remainder is shifted by two bits. -/
def step (s : RootState) : RootState :=
  if s.root < s.remainder then
    ⟨2 * s.root + 1, 4 * (s.remainder - s.root - 1) + 3⟩
  else
    ⟨2 * s.root, 4 * s.remainder⟩

theorem step_invariant (s : RootState) (h : s.remainder ≤ 2 * s.root) :
    s.step.root ^ 2 + s.step.remainder = 4 * (s.root ^ 2 + s.remainder) ∧
      s.step.remainder ≤ 2 * s.step.root := by
  by_cases hb : s.root < s.remainder
  · have hR : s.remainder = (s.remainder - s.root - 1) + s.root + 1 := by omega
    simp only [step, if_pos hb]
    constructor
    · nth_rw 2 [hR]
      ring
    · omega
  · simp only [step, if_neg hb]
    constructor
    · ring
    · omega

theorem root_is_sqrt (s : RootState) (h : s.remainder ≤ 2 * s.root) :
    s.root = Nat.sqrt (s.root ^ 2 + s.remainder) := by
  rw [Nat.eq_sqrt']
  exact ⟨Nat.le_add_right _ _, by nlinarith⟩

end RootState

/-- Binary restoring square root for the radicands `2 · 4^n`. -/
def rootPrefix : ℕ → RootState
  | 0 => ⟨1, 1⟩
  | n + 1 => (rootPrefix n).step

theorem rootPrefix_invariant (n : ℕ) :
    (rootPrefix n).root ^ 2 + (rootPrefix n).remainder = 2 * 4 ^ n ∧
      (rootPrefix n).remainder ≤ 2 * (rootPrefix n).root := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hValue, hRemainder⟩ := (rootPrefix n).step_invariant ih.2
    rw [ih.1] at hValue
    exact ⟨by rw [rootPrefix, hValue, pow_succ]; ring, hRemainder⟩

/-- The two registers require only a linear number of bits in the precision. -/
theorem rootPrefix_bounds (n : ℕ) :
    (rootPrefix n).root < 2 ^ (n + 1) ∧ (rootPrefix n).remainder < 2 ^ (n + 2) := by
  have hRoot : (rootPrefix n).root < 2 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [rootPrefix, pow_succ]
      unfold RootState.step
      split <;> dsimp only <;> omega
  have hRemainder := (rootPrefix_invariant n).2
  refine ⟨hRoot, ?_⟩
  change (rootPrefix n).remainder < 2 ^ ((n + 1) + 1)
  rw [pow_succ]
  omega

/-- A binary algorithm for the floor of `2^precision / √2`. -/
def powerInverseSqrtTwoFloor : ℕ → ℕ
  | 0 => 0
  | n + 1 => (rootPrefix n).root

theorem powerInverseSqrtTwoFloor_eq (n : ℕ) :
    powerInverseSqrtTwoFloor n = inverseSqrtTwoFloor (2 ^ n) := by
  cases n with
  | zero => decide
  | succ n =>
    have hBase : ((2 : ℕ) ^ n) ^ 2 = 4 ^ n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      rfl
    have hPow : ((2 : ℕ) ^ (n + 1)) ^ 2 = 2 * (2 * 4 ^ n) := by
      rw [pow_succ (2 : ℕ) n, mul_pow, hBase]
      ring
    have h := (rootPrefix n).root_is_sqrt (rootPrefix_invariant n).2
    rw [(rootPrefix_invariant n).1] at h
    simpa only [powerInverseSqrtTwoFloor, inverseSqrtTwoFloor, hPow,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using h

/-- The exact rounded term in the ticket sizes can be computed by the restoring recurrence. -/
theorem inverseSqrtTwoFloor_eighth_eq (bits : ℕ) (hbits : 3 ≤ bits) :
    inverseSqrtTwoFloor (2 ^ bits / 8) = powerInverseSqrtTwoFloor (bits - 3) := by
  rw [powerInverseSqrtTwoFloor_eq]
  have hPower : (2 : ℕ) ^ bits = 8 * 2 ^ (bits - 3) := by
    change (2 : ℕ) ^ bits = 2 ^ 3 * 2 ^ (bits - 3)
    rw [← pow_add (2 : ℕ) 3, show 3 + (bits - 3) = bits by omega]
  rw [hPower, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

end QSampVerif.DyadicTickets
