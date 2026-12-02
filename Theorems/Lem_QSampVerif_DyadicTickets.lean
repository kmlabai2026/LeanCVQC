import Mathlib

set_option autoImplicit false

namespace QSampVerif.DyadicTickets

/-- The common sine and cosine of the real rotation used to implement the phase gate. -/
noncomputable def inverseSqrtTwo : ℝ := (Real.sqrt 2)⁻¹

theorem inverseSqrtTwo_pos : 0 < inverseSqrtTwo := by
  unfold inverseSqrtTwo
  positivity

theorem inverseSqrtTwo_sq : inverseSqrtTwo ^ 2 = 1 / 2 := by
  rw [inverseSqrtTwo, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem inverseSqrtTwo_lt_one : inverseSqrtTwo < 1 := by
  apply (sq_lt_sq₀ inverseSqrtTwo_pos.le zero_le_one).mp
  rw [inverseSqrtTwo_sq]
  norm_num

/-- Coefficients of the four active signed real operators in the half-scale rotation. -/
noncomputable def coefficients : Fin 4 → ℝ :=
  ![(1 + inverseSqrtTwo) / 4, (1 - inverseSqrtTwo) / 4,
    inverseSqrtTwo / 4, inverseSqrtTwo / 4]

theorem coefficients_nonneg (i : Fin 4) : 0 ≤ coefficients i := by
  fin_cases i <;> simp [coefficients] <;>
    linarith only [inverseSqrtTwo_pos, inverseSqrtTwo_lt_one]

/-- Integer rounding of `n / √2` using integer division and square root. -/
def inverseSqrtTwoFloor (n : ℕ) : ℕ := Nat.sqrt (n ^ 2 / 2)

theorem inverseSqrtTwoFloor_bounds (n : ℕ) :
    (inverseSqrtTwoFloor n : ℝ) ≤ (n : ℝ) * inverseSqrtTwo ∧
      (n : ℝ) * inverseSqrtTwo < (inverseSqrtTwoFloor n : ℝ) + 1 := by
  let k := inverseSqrtTwoFloor n
  have hLower : k ^ 2 * 2 ≤ n ^ 2 :=
    (Nat.le_div_iff_mul_le (by decide)).mp (Nat.sqrt_le' _)
  have hUpper : n ^ 2 < (k + 1) ^ 2 * 2 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_sqrt' _)
  have hLowerReal : (k : ℝ) ^ 2 * 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hLower
  have hUpperReal : (n : ℝ) ^ 2 < ((k : ℝ) + 1) ^ 2 * 2 := by exact_mod_cast hUpper
  have hSquare : ((n : ℝ) * inverseSqrtTwo) ^ 2 = (n : ℝ) ^ 2 / 2 := by
    rw [mul_pow, inverseSqrtTwo_sq]
    ring
  have hNonneg : 0 ≤ (n : ℝ) * inverseSqrtTwo :=
    mul_nonneg (Nat.cast_nonneg n) inverseSqrtTwo_pos.le
  refine ⟨(sq_le_sq₀ (Nat.cast_nonneg k) hNonneg).mp ?_,
    (sq_lt_sq₀ hNonneg (by positivity : 0 ≤ (k : ℝ) + 1)).mp ?_⟩
  · rw [hSquare]
    linarith only [hLowerReal]
  · rw [hSquare]
    linarith only [hUpperReal]

theorem inverseSqrtTwoFloor_le (n : ℕ) : inverseSqrtTwoFloor n ≤ n := by
  have h := (inverseSqrtTwoFloor_bounds n).1.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg n) inverseSqrtTwo_lt_one.le)
  exact_mod_cast h

private def eighths (bits : ℕ) : ℕ := 2 ^ bits / 8

/-- Round in pairs of tickets. The first two sizes share their rounding term with
opposite signs, keeping their sum constant. -/
def activeSizes (bits : ℕ) : Fin 4 → ℕ :=
  let a := eighths bits
  let k := inverseSqrtTwoFloor a
  ![2 * (a + k), 2 * (a - k), 2 * k, 2 * k]

theorem activeSizes_even (bits : ℕ) (i : Fin 4) : Even (activeSizes bits i) := by
  fin_cases i <;> exact even_two_mul _

private theorem activeSizes_sum (bits : ℕ) :
    ∑ i, activeSizes bits i = 4 * (eighths bits + inverseSqrtTwoFloor (eighths bits)) := by
  rw [Fin.sum_univ_four]
  have hk := inverseSqrtTwoFloor_le (eighths bits)
  simp [activeSizes]
  omega

theorem activeSizes_sum_le (bits : ℕ) : ∑ i, activeSizes bits i ≤ 2 ^ bits := by
  rw [activeSizes_sum]
  have hk := inverseSqrtTwoFloor_le (eighths bits)
  have ha : eighths bits * 8 ≤ 2 ^ bits := Nat.div_mul_le_self _ _
  omega

/-- The unused tickets are split between the identity and its negative. -/
def fillerSize (bits : ℕ) : ℕ :=
  (2 ^ bits - ∑ i, activeSizes bits i) / 2

/-- Six consecutive intervals, ordered by the four active operators, then `+I` and `−I`. -/
def sizes (bits : ℕ) (i : Fin 6) : ℕ :=
  Fin.addCases (motive := fun _ : Fin (4 + 2) => ℕ)
    (activeSizes bits) (fun _ => fillerSize bits) i

@[simp] theorem sizes_active (bits : ℕ) (i : Fin 4) :
    sizes bits (i.castAdd 2) = activeSizes bits i := Fin.addCases_left i

@[simp] theorem sizes_filler (bits : ℕ) (i : Fin 2) :
    sizes bits (i.natAdd 4) = fillerSize bits := Fin.addCases_right i

theorem sizes_sum (bits : ℕ) (hbits : 1 ≤ bits) : ∑ i, sizes bits i = 2 ^ bits := by
  rw [Fin.sum_univ_add (a := 4) (b := 2), Fin.sum_univ_two]
  simp only [sizes_active, sizes_filler, fillerSize, activeSizes_sum]
  have hAvail := activeSizes_sum_le bits
  rw [activeSizes_sum] at hAvail
  have hEven : 2 ∣ (2 : ℕ) ^ bits := Nat.pow_dvd_pow 2 hbits
  have hHalf := Nat.div_mul_cancel hEven
  omega

/-- Each active interval differs from its target size by less than two tickets. -/
theorem activeSizes_error (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 4) :
    |(activeSizes bits i : ℝ) - (2 : ℝ) ^ bits * coefficients i| < 2 := by
  by_cases hlarge : 3 ≤ bits
  · have hDiv : 8 ∣ (2 : ℕ) ^ bits := Nat.pow_dvd_pow 2 hlarge
    have hScaleNat : eighths bits * 8 = 2 ^ bits := Nat.div_mul_cancel hDiv
    have hScale : (2 : ℝ) ^ bits = (eighths bits : ℝ) * 8 := by
      exact_mod_cast hScaleNat.symm
    have hk := inverseSqrtTwoFloor_le (eighths bits)
    obtain ⟨hl, hu⟩ := inverseSqrtTwoFloor_bounds (eighths bits)
    rw [hScale, abs_lt]
    fin_cases i <;> simp [activeSizes, coefficients, Nat.cast_sub hk] <;>
      constructor <;> linarith only [hl, hu]
  · have hSmall : bits = 1 ∨ bits = 2 := by omega
    rw [abs_lt]
    rcases hSmall with rfl | rfl <;> fin_cases i <;> constructor <;>
      norm_num [activeSizes, eighths, inverseSqrtTwoFloor, coefficients] <;>
      linarith only [inverseSqrtTwo_pos, inverseSqrtTwo_lt_one]

/-- Error bound on the normalized weight of one active interval. -/
theorem activeWeight_error (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 4) :
    |(sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits - coefficients i| <
      2 / (2 : ℝ) ^ bits := by
  have hDenom : (0 : ℝ) < 2 ^ bits := by positivity
  have hIdentity : (sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits - coefficients i =
      ((activeSizes bits i : ℝ) - (2 : ℝ) ^ bits * coefficients i) / (2 : ℝ) ^ bits := by
    rw [sizes_active]
    field_simp
  rw [hIdentity, abs_div, abs_of_pos hDenom, div_lt_div_iff_of_pos_right hDenom]
  exact activeSizes_error bits hbits i

/-- The sum of absolute errors on the four active weights. The filler weights agree
exactly, so their contributions cancel when weighted by opposite operators. -/
theorem activeWeight_totalError (bits : ℕ) (hbits : 1 ≤ bits) :
    ∑ i : Fin 4, |(sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits - coefficients i| <
      8 / (2 : ℝ) ^ bits := by
  calc
    _ < ∑ _ : Fin 4, 2 / (2 : ℝ) ^ bits :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun i _ => activeWeight_error bits hbits i)
    _ = _ := by simp; ring

end QSampVerif.DyadicTickets
