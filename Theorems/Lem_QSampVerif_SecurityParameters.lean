import Theorems.Lem_QSampVerif_NativeParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Degree

set_option autoImplicit false

namespace QSampVerif

/-- The security scale in Section 14, including the logarithm of the target size. -/
def protocolScale (lam g : ℕ) : ℕ := lam + Nat.clog 2 (g + 2) + 1

/-- The same scale bounds the input length to a fixed prover or distinguisher polynomial. -/
theorem protocolScale_exp_bound (lam g : ℕ) : (lam + g + 1 : ℝ) ≤ Real.exp (protocolScale lam g) := by
  let d := Nat.clog 2 (g + 2)
  have hg : (g : ℝ) + 2 ≤ (2 : ℝ) ^ d := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (g + 2)
  have hBase : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hd : (2 : ℝ) ^ d ≤ Real.exp d := by
    simpa only [Real.exp_one_pow] using pow_le_pow_left₀ (by norm_num) hBase d
  have hProduct := mul_nonneg (Nat.cast_nonneg (α := ℝ) lam) (Nat.cast_nonneg (α := ℝ) g)
  calc
    _ ≤ ((lam : ℝ) + 1) * (g + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) lam]
    _ ≤ Real.exp lam * Real.exp d :=
      mul_le_mul (by linarith [Real.add_one_le_exp (lam : ℝ)]) (hg.trans hd)
        (by positivity) (by positivity)
    _ ≤ Real.exp (protocolScale lam g) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp [protocolScale, d]

/-- Every fixed polynomial in the joint verifier and target input size is bounded by an
exponential linear in the paper's security scale, with a coefficient depending on the polynomial. -/
theorem polynomial_eval_le_exp_protocolScale (q : Polynomial ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ lam g : ℕ, ((q.eval (lam + g : ℕ) : ℕ) : ℝ) ≤
      Real.exp (B * protocolScale lam g) := by
  let S : ℕ := ∑ i ∈ q.support, q.coeff i
  refine ⟨(S : ℝ) + q.natDegree, by positivity, ?_⟩
  intro lam g
  let μ := protocolScale lam g
  have hMu : (1 : ℝ) ≤ μ := by exact_mod_cast (by simp [μ, protocolScale] : 1 ≤ μ)
  have hSize : (lam + g : ℝ) ≤ Real.exp μ := by
    linarith [protocolScale_exp_bound lam g]
  have hTerm (i : ℕ) (hi : i ∈ q.support) :
      (lam + g : ℝ) ^ i ≤ Real.exp ((q.natDegree : ℝ) * μ) := by
    have hDegree := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    calc
      _ ≤ (Real.exp (μ : ℝ)) ^ i := pow_le_pow_left₀ (by positivity) hSize i
      _ = Real.exp ((i : ℝ) * μ) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hDegree) (by positivity))
  have hS : (S : ℝ) ≤ Real.exp (S * (μ : ℝ)) := by
    have hE := Real.add_one_le_exp ((S : ℝ) * μ)
    have hSMu := mul_le_mul_of_nonneg_left hMu (Nat.cast_nonneg (α := ℝ) S)
    linarith
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
  change (∑ i ∈ q.support, (q.coeff i : ℝ) * (lam + g : ℝ) ^ i) ≤ _
  calc
    _ ≤ ∑ i ∈ q.support, (q.coeff i : ℝ) * Real.exp ((q.natDegree : ℝ) * μ) := by
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hTerm i hi) (by positivity)
    _ = (S : ℝ) * Real.exp ((q.natDegree : ℝ) * μ) := by
      rw [← Finset.sum_mul]
      simp [S]
    _ ≤ Real.exp ((S : ℝ) * μ) * Real.exp ((q.natDegree : ℝ) * μ) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    _ = _ := by rw [← Real.exp_add, add_mul]

/-- Raising the security scale to a fixed integer power makes the scheme's subexponential
exponent at least cubic in that scale. -/
theorem crypto_security_exponent (μ b : ℕ) (a : ℝ) (hμ : 1 ≤ μ) (hb : 3 ≤ (b : ℝ) * a) :
    (μ : ℝ) ^ 3 ≤ ((μ ^ b : ℕ) : ℝ) ^ a := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  rw [← Real.rpow_natCast, Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hμ : (1 : ℝ) ≤ μ) hb

/-- The security exponent can be chosen once for the scheme and used for every circuit size. -/
theorem exists_crypto_security_power (a : ℝ) (ha : 0 < a) : ∃ b : ℕ, 0 < b ∧ 3 < (b : ℝ) * a := by
  obtain ⟨b, hb⟩ := exists_nat_gt (3 / a)
  have hPower := (div_lt_iff₀ ha).mp hb
  refine ⟨b, ?_, hPower⟩
  by_contra! h
  have hZero : b = 0 := Nat.eq_zero_of_le_zero h
  norm_num [hZero] at hPower

/-- For every fixed quadratic overhead bound, the scheme at security parameter `μ^b`
covers simulations of that size and their aggregated error is at most `exp(-μ)`.
The threshold is uniform over all targets at or above the security scale. -/
theorem crypto_overhead_covered (a c₁ c₂ B : ℝ) (b κ₀ : ℕ) (hb₀ : 0 < b)
    (hb : 3 ≤ (b : ℝ) * a) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      κ₀ ≤ μ ^ b ∧
      Real.exp (B * (μ : ℝ) ^ 2) ≤ Real.exp (c₁ * ((μ ^ b : ℕ) : ℝ) ^ a) ∧
      Real.exp (B * (μ : ℝ) ^ 2) * Real.exp (-(c₂ * ((μ ^ b : ℕ) : ℝ) ^ a)) ≤
        Real.exp (-(μ : ℝ)) := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge (B / c₁)
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge ((B + 1) / c₂)
  refine ⟨max 1 (max κ₀ (max k₁ k₂)), ?_⟩
  intro μ hμ
  have hOne : 1 ≤ μ := le_trans (le_max_left ..) hμ
  have hK₀ : κ₀ ≤ μ := le_trans (le_max_left _ _)
    ((le_max_right 1 _).trans hμ)
  have hK₁ : k₁ ≤ μ := le_trans (le_max_left _ _)
    ((le_max_right κ₀ _).trans ((le_max_right 1 _).trans hμ))
  have hK₂ : k₂ ≤ μ := le_trans (le_max_right _ _)
    ((le_max_right κ₀ _).trans ((le_max_right 1 _).trans hμ))
  have hCube := crypto_security_exponent μ b a hOne hb
  have hOneR : (1 : ℝ) ≤ μ := by exact_mod_cast hOne
  have hSquare : (μ : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
  have hFirst : B ≤ c₁ * μ := by
    have h := (div_le_iff₀ hc₁).mp (hk₁.trans (by exact_mod_cast hK₁ : (k₁ : ℝ) ≤ μ))
    linarith
  have hSecond : B + 1 ≤ c₂ * μ := by
    have h := (div_le_iff₀ hc₂).mp (hk₂.trans (by exact_mod_cast hK₂ : (k₂ : ℝ) ≤ μ))
    linarith
  have hFirstCube := mul_le_mul_of_nonneg_right hFirst (sq_nonneg (μ : ℝ))
  have hSecondCube := mul_le_mul_of_nonneg_right hSecond (sq_nonneg (μ : ℝ))
  have h₁ := mul_le_mul_of_nonneg_left hCube hc₁.le
  have h₂ := mul_le_mul_of_nonneg_left hCube hc₂.le
  refine ⟨hK₀.trans (le_self_pow₀ hOne hb₀.ne'), Real.exp_le_exp.mpr (by nlinarith), ?_⟩
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- The eventual linear exponent for the native error, once the cubic decay dominates
the quadratic overhead and any fixed multiplier. -/
theorem cubic_decay_le_exp (A C : ℝ) (hC : 0 ≤ C) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      C * Real.exp (A * (μ : ℝ) ^ 2 - (μ : ℝ) ^ 3 / 16) ≤ Real.exp (-(μ : ℝ)) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (16 * (A + C + 1))
  refine ⟨max 1 k, ?_⟩
  intro μ hμ
  have hOne : (1 : ℝ) ≤ μ := by exact_mod_cast (le_trans (le_max_left 1 k) hμ)
  have hkμ : (k : ℝ) ≤ μ := by exact_mod_cast (le_trans (le_max_right 1 k) hμ)
  have hSquare : (μ : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
  have hCube := mul_le_mul_of_nonneg_right (hk.trans hkμ) (sq_nonneg (μ : ℝ))
  have hCSquare := mul_le_mul_of_nonneg_left (show 1 ≤ (μ : ℝ) ^ 2 by linarith) hC
  calc
    _ ≤ Real.exp C * Real.exp (A * (μ : ℝ) ^ 2 - (μ : ℝ) ^ 3 / 16) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C]) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)

/-- A fixed sum of errors at the paper's security scale has a common exponential rate
in `lam`, even when the entry threshold depends on the prover or distinguisher polynomial. -/
theorem sum_exp_protocolScale_le {I : Type*} [Fintype I] (ε : I → ℝ) (lam g : ℕ)
    (hLam : 2 * Fintype.card I ≤ lam) (hε : ∀ i, ε i ≤ Real.exp (-(protocolScale lam g : ℝ))) :
    (∑ i, ε i) ≤ Real.exp (-((1 / 2 : ℝ) * lam)) := by
  have hScale : (lam : ℝ) ≤ protocolScale lam g := by
    exact_mod_cast (by unfold protocolScale; omega : lam ≤ protocolScale lam g)
  have hCount : (Fintype.card I : ℝ) ≤ (lam : ℝ) / 2 := by
    have h := (show (2 : ℝ) * Fintype.card I ≤ lam by exact_mod_cast hLam)
    linarith
  calc
    _ ≤ (Fintype.card I : ℝ) * Real.exp (-(protocolScale lam g : ℝ)) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hε i)
    _ ≤ Real.exp ((lam : ℝ) / 2) * Real.exp (-(lam : ℝ)) :=
      mul_le_mul (by linarith [Real.add_one_le_exp ((lam : ℝ) / 2)])
        (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end QSampVerif
