import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace QSampVerif

/-- The side length of the square preparation grid, rounded up to supply at least `n` qubits. -/
def preparationGridSide (n : ℕ) : ℕ :=
  if n.sqrt ^ 2 = n then n.sqrt else n.sqrt + 1

/-- The grid side is the least natural with square at least the required preparation count. -/
theorem preparationGridSide_le_iff (n r : ℕ) : preparationGridSide n ≤ r ↔ n ≤ r ^ 2 := by
  unfold preparationGridSide
  split_ifs with hs
  · constructor
    · intro h
      exact hs.symm.le.trans (Nat.pow_le_pow_left h 2)
    · intro h
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hs.le.trans h)
  · constructor
    · intro hr
      exact (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left hr 2)
    · intro hr
      by_contra! h
      have hSmall : r ≤ n.sqrt := by omega
      exact hs (le_antisymm (Nat.sqrt_le' n) (hr.trans (Nat.pow_le_pow_left hSmall 2)))

/-- The square number `K` in Protocol 14.1 supplies at least `max m d` preparations and is
strictly smaller than four times that count when it is positive. -/
theorem preparationGrid_size_bounds (n : ℕ) (hn : 0 < n) :
    n ≤ preparationGridSide n ^ 2 ∧ preparationGridSide n ^ 2 < 4 * n := by
  refine ⟨(preparationGridSide_le_iff _ _).mp le_rfl, ?_⟩
  unfold preparationGridSide
  split_ifs with hs
  · rw [hs]
    omega
  · have hRoot : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
    have hFloor := Nat.sqrt_le' n
    calc
      (n.sqrt + 1) ^ 2 ≤ (2 * n.sqrt) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * n.sqrt ^ 2 := by ring
      _ < 4 * n := by omega

/-- The distillation parameters in Section 14 satisfy the tree capacity condition
for `d = 8 μ`, `h = μ^3`, and depth `⌈log₂(h + 2d + 1)⌉`. For either tree arity in the
protocol, the number of leaves is bounded by a polynomial in `μ`. -/
theorem distillation_capacity_and_leaf_bound (μ : ℕ) (hμ : 1 ≤ μ) (b : ℕ) (hb : b ≤ 16) :
    let d := 8 * μ
    let h := μ ^ 3
    let depth := Nat.clog 2 (h + 2 * d + 1)
    h + 2 * d < 2 ^ depth ∧ b ^ depth ≤ (36 * μ ^ 3) ^ 4 := by
  dsimp only
  set n := μ ^ 3 + 2 * (8 * μ) + 1
  set depth := Nat.clog 2 n
  have hn : 1 < n := by dsimp [n]; omega
  have hDepth := Nat.clog_pos (by decide : 1 < 2) hn
  have hCover : n ≤ 2 ^ depth := Nat.le_pow_clog (by decide) n
  have hPrev : 2 ^ (depth - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn
  have hDepthEq : depth = depth - 1 + 1 := by omega
  have hPower : 2 ^ depth = 2 ^ (depth - 1) * 2 := by
    conv_lhs => rw [hDepthEq, pow_succ]
  have hUpper : 2 ^ depth ≤ 2 * n := by omega
  have hμcube : μ ≤ μ ^ 3 := by
    calc
      μ = μ * 1 := by simp
      _ ≤ μ * μ ^ 2 := by gcongr; exact Nat.one_le_pow 2 μ hμ
      _ = μ ^ 3 := by ring
  have hnUpper : n ≤ 18 * μ ^ 3 := by dsimp [n]; omega
  constructor
  · change n - 1 < 2 ^ depth
    omega
  · calc
      b ^ depth ≤ 16 ^ depth := Nat.pow_le_pow_left hb _
      _ = (2 ^ depth) ^ 4 := by rw [show 16 = 2 ^ 4 by decide, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (36 * μ ^ 3) ^ 4 := by
        apply Nat.pow_le_pow_left _ 4
        omega

/-- The concatenation level of Section 14 is positive for a security scale of at least two.
It gives distance at least `μ^3` and block length strictly below `7 μ^6`. -/
theorem authentication_code_parameter_bounds (μ : ℕ) (hμ : 2 ≤ μ) :
    let v := Nat.clog 3 (μ ^ 3)
    1 ≤ v ∧ μ ^ 3 ≤ 3 ^ v ∧ 7 ^ v < 7 * μ ^ 6 := by
  dsimp only
  set v := Nat.clog 3 (μ ^ 3)
  have hCube : 1 < μ ^ 3 := by
    exact (by decide : 1 < (2 : ℕ) ^ 3).trans_le (Nat.pow_le_pow_left hμ 3)
  have hv : 0 < v := Nat.clog_pos (by decide) hCube
  have hPrev : 3 ^ (v - 1) < μ ^ 3 := Nat.pow_pred_clog_lt_self (by decide) hCube
  have hLength : 7 ^ v = 7 * 7 ^ (v - 1) := by
    nth_rw 1 [show v = v - 1 + 1 by omega]
    rw [pow_succ']
  refine ⟨hv, Nat.le_pow_clog (by decide) _, ?_⟩
  calc
    7 ^ v = 7 * 7 ^ (v - 1) := hLength
    _ ≤ 7 * (3 ^ (v - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm (v - 1), pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ < 7 * (μ ^ 3) ^ 2 := by gcongr
    _ = 7 * μ ^ 6 := by rw [← pow_mul]

/-- The coefficient budget in Section 14 is bounded by using `K^j` for each binomial
coefficient and the common exponent `d` for every term. -/
theorem source_weight_le (K d t : ℕ) (hK : 1 ≤ K) :
    2 ^ (t + 1) * (∑ j ∈ Finset.range d, K.choose j * (2 ^ 60) ^ j) ≤
      2 ^ (t + 1) * d * (2 ^ 60 * K) ^ d := by
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _j ∈ Finset.range d, (2 ^ 60 * K) ^ d := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        K.choose j * (2 ^ 60) ^ j ≤ K ^ j * (2 ^ 60) ^ j :=
          Nat.mul_le_mul_right _ (Nat.choose_le_pow K j)
        _ = (2 ^ 60 * K) ^ j := by rw [mul_pow, mul_comm]
        _ ≤ (2 ^ 60 * K) ^ d := by
          apply pow_le_pow_right₀
          · exact Nat.mul_pos (by decide) hK
          · exact (Finset.mem_range.mp hj).le
    _ = _ := by simp

/-- The combined preparation and authentication error in Section 14 has a common
exponential factor as soon as the preparation cutoff and code distance are at least `μ^3`. -/
theorem native_error_le (μ h distance J M : ℕ) (hh : μ ^ 3 ≤ h)
    (hDistance : μ ^ 3 ≤ distance) :
    2 * (J : ℝ) * Real.exp (-(h : ℝ) / 16) + M * (2 / 3 : ℝ) ^ distance ≤
      (2 * J + M : ℝ) * Real.exp (-(μ : ℝ) ^ 3 / 16) := by
  have hH : (μ : ℝ) ^ 3 ≤ h := by exact_mod_cast hh
  have hD : (μ : ℝ) ^ 3 ≤ distance := by exact_mod_cast hDistance
  have hPrep : Real.exp (-(h : ℝ) / 16) ≤ Real.exp (-(μ : ℝ) ^ 3 / 16) :=
    Real.exp_le_exp.mpr (by linarith)
  have hBase : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hAuth : (2 / 3 : ℝ) ^ distance ≤ Real.exp (-(μ : ℝ) ^ 3 / 16) := by
    calc
      _ ≤ Real.exp (-(1 / 3)) ^ distance := pow_le_pow_left₀ (by norm_num) hBase _
      _ = Real.exp (-(distance : ℝ) / 3) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(μ : ℝ) ^ 3 / 16) :=
        Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) distance])
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hPrep (by positivity))
    (mul_le_mul_of_nonneg_left hAuth (Nat.cast_nonneg _))

private theorem pow_le_exp_mul {x a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ Real.exp a) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * a) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx hxa n

/-- An explicit version of the weighted native error estimate in Section 14. If the counts
`K` and `2J + M` are at most `e^(B μ)`, the coefficient budget contributes a quadratic
exponent while preparation and authentication contribute a negative cubic exponent. -/
theorem weighted_native_error_le (μ K h distance J M : ℕ) (B : ℝ)
    (hμ : 1 ≤ μ) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hCountK : (K : ℝ) ≤ Real.exp (B * μ))
    (hCounts : (2 * J + M : ℝ) ≤ Real.exp (B * μ))
    (hh : μ ^ 3 ≤ h) (hDistance : μ ^ 3 ≤ distance) :
    let d := 8 * μ
    let t := 256 * d
    let W : ℕ := 2 ^ (t + 1) * (∑ j ∈ Finset.range d, K.choose j * (2 ^ 60) ^ j)
    (16 : ℝ) ^ d * W *
      (2 * (J : ℝ) * Real.exp (-(h : ℝ) / 16) + M * (2 / 3 : ℝ) ^ distance) ≤
      Real.exp ((2569 + 9 * B) * (μ : ℝ) ^ 2 - (μ : ℝ) ^ 3 / 16) := by
  dsimp only
  set d := 8 * μ
  set t := 256 * d
  set W : ℕ := 2 ^ (t + 1) * (∑ j ∈ Finset.range d, K.choose j * (2 ^ 60) ^ j)
  have hMu : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hd : (d : ℝ) = 8 * μ := by norm_num [d]
  have ht : (t : ℝ) = 256 * d := by norm_num [t]
  have hTwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hSixteen : (16 : ℝ) ^ d ≤ Real.exp ((d : ℝ) * 4) := by
    apply pow_le_exp_mul (by norm_num)
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num, Nat.cast_ofNat, mul_one] using
      pow_le_exp_mul (by norm_num : 0 ≤ (2 : ℝ)) hTwo 4
  have hSixty : (2 : ℝ) ^ 60 * K ≤ Real.exp (60 + B * μ) := by
    rw [Real.exp_add]
    apply mul_le_mul (pow_le_exp_mul (by norm_num) hTwo 60 |>.trans_eq (by norm_num)) hCountK
    · positivity
    · positivity
  have hW : (W : ℝ) ≤ (2 : ℝ) ^ (t + 1) * d * ((2 : ℝ) ^ 60 * K) ^ d := by
    exact_mod_cast source_weight_le K d t hK
  have hT : (2 : ℝ) ^ (t + 1) ≤ Real.exp (t + 1) := by
    simpa using pow_le_exp_mul (by norm_num) hTwo (t + 1)
  have hD : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hWExp : (W : ℝ) ≤ Real.exp ((t + 1 : ℝ) + d + d * (60 + B * μ)) := by
    calc
      _ ≤ (2 : ℝ) ^ (t + 1) * d * ((2 : ℝ) ^ 60 * K) ^ d := hW
      _ ≤ Real.exp (t + 1) * Real.exp d * Real.exp (d * (60 + B * μ)) := by
        gcongr with _
        exact pow_le_exp_mul (by positivity) hSixty d
      _ = _ := by simp only [← Real.exp_add]
  have hNative : 2 * (J : ℝ) * Real.exp (-(h : ℝ) / 16) + M * (2 / 3 : ℝ) ^ distance ≤
      Real.exp (B * μ - (μ : ℝ) ^ 3 / 16) := by
    refine (native_error_le μ h distance J M hh hDistance).trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    rw [show -(μ : ℝ) ^ 3 / 16 = -((μ : ℝ) ^ 3 / 16) by ring]
    exact mul_le_mul_of_nonneg_right hCounts (Real.exp_pos _).le
  calc
    _ ≤ Real.exp ((d : ℝ) * 4) * Real.exp ((t + 1 : ℝ) + d + d * (60 + B * μ)) *
        Real.exp (B * μ - (μ : ℝ) ^ 3 / 16) := by gcongr
    _ = Real.exp ((d : ℝ) * 4 + ((t + 1 : ℝ) + d + d * (60 + B * μ)) +
        (B * μ - (μ : ℝ) ^ 3 / 16)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [ht, hd]
      have hMuSq : (μ : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
      have hBMu := mul_le_mul_of_nonneg_left hMuSq hB
      nlinarith

end QSampVerif
