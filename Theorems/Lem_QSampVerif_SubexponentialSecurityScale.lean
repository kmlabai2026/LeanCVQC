import Definitions.Def_QSampVerif_IsSubexpQFHE

set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

/-- One fixed power and error function provide every eventual simulation
budget, with room for an exponential quadratic loss. -/
def QFHEPowerSecurity (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
    let κ := μ ^ b
    let σ := Real.exp (budget * (μ : ℝ)^2)
    (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ σ →
      indcpaAdvantage S κ L A ≤ η μ) ∧
    (∀ L, S.CorrectWithin κ L σ (η μ)) ∧
    Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ))

/-- The polynomial security parameter from the paper absorbs an exponential quadratic
simulation budget and loss factor, eventually uniformly in the public depth bound. -/
theorem IsSubexpQFHE.powerSecurityWithLoss {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧ QFHEPowerSecurity S b η := by
  obtain ⟨_, a, c₁, c₂, κ₀, ha, _, hc₁, hc₂, hCrypto⟩ := hS
  obtain ⟨b, hb⟩ := exists_nat_gt (3 / a)
  have hbPower : (3 : ℝ) < (b : ℝ) * a := (div_lt_iff₀ ha).mp hb
  have hbpos : 0 < b := by
    by_contra h
    have hz : b = 0 := by omega
    simp [hz] at hbPower
    linarith
  let η (μ : ℕ) := Real.exp (-(c₂ * ((μ ^ b : ℕ) : ℝ) ^ a))
  refine ⟨b, η, hbpos, fun _ => Real.exp_pos _, ?_⟩
  intro budget loss
  let M := 1 + κ₀ + ⌈budget / c₁⌉₊ + ⌈(loss + 1) / c₂⌉₊
  refine ⟨M, fun μ hμ => ?_⟩
  have hμκ : κ₀ ≤ μ := by unfold M at hμ; omega
  have hμone : 1 ≤ μ := by unfold M at hμ; omega
  have hμoneR : (1 : ℝ) ≤ μ := by exact_mod_cast hμone
  have hμnonneg : 0 ≤ (μ : ℝ) := Nat.cast_nonneg _
  have hκ : κ₀ ≤ μ ^ b := hμκ.trans (by
    calc
      μ = μ ^ 1 := (pow_one _).symm
      _ ≤ μ ^ b := Nat.pow_le_pow_right (by omega) (by omega))
  have hPower : (μ : ℝ)^3 ≤ ((μ ^ b : ℕ) : ℝ)^a := calc
    (μ : ℝ)^3 = (μ : ℝ) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    _ ≤ (μ : ℝ)^((b : ℝ) * a) := Real.rpow_le_rpow_of_exponent_le hμoneR hbPower.le
    _ = _ := by rw [Real.rpow_mul hμnonneg, Real.rpow_natCast, Nat.cast_pow]
  have hBudget : budget ≤ c₁ * (μ : ℝ) := by
    have hceil : ⌈budget / c₁⌉₊ ≤ μ := by unfold M at hμ; omega
    have hdiv : budget / c₁ ≤ (μ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    simpa only [mul_comm] using (div_le_iff₀ hc₁).mp hdiv
  have hLoss : loss + 1 ≤ c₂ * (μ : ℝ) := by
    have hceil : ⌈(loss + 1) / c₂⌉₊ ≤ μ := by unfold M at hμ; omega
    have hdiv : (loss + 1) / c₂ ≤ (μ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    simpa only [mul_comm] using (div_le_iff₀ hc₂).mp hdiv
  have hBudget' : budget * (μ : ℝ)^2 ≤ c₁ * ((μ ^ b : ℕ) : ℝ)^a := calc
    _ ≤ (c₁ * (μ : ℝ)) * (μ : ℝ)^2 := mul_le_mul_of_nonneg_right hBudget (sq_nonneg _)
    _ = c₁ * (μ : ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPower hc₁.le
  have hLoss' : (loss + 1) * (μ : ℝ)^2 ≤ c₂ * ((μ ^ b : ℕ) : ℝ)^a := calc
    _ ≤ (c₂ * (μ : ℝ)) * (μ : ℝ)^2 := mul_le_mul_of_nonneg_right hLoss (sq_nonneg _)
    _ = c₂ * (μ : ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPower hc₂.le
  have hBound := Real.exp_le_exp.mpr hBudget'
  refine ⟨fun L A hValid hSize => (hCrypto (μ ^ b) hκ L).1 A hValid (hSize.trans hBound), ?_, ?_⟩
  · intro L C hValid hDepth hSize
    exact (hCrypto (μ ^ b) hκ L).2 C hValid hDepth (hSize.trans hBound)
  · dsimp only [η]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hSquare : (μ : ℝ) ≤ (μ : ℝ)^2 := by
      rw [pow_two]
      nlinarith [mul_nonneg (sub_nonneg.mpr hμoneR) hμnonneg]
    linarith


private theorem natPolynomial_eval_le_monomial (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤ p.eval 1 * (m + 1) ^ p.natDegree := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hDegree := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ m) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hDegree))

/-- A fixed natural-coefficient polynomial preserves an exponential
resource bound at any scale bounded below by one. -/
theorem natPolynomial_eval_le_exp_of_one_le (p : Polynomial ℕ) {m : ℕ} {a scale : ℝ}
    (ha : 1 ≤ a) (hScale : 0 ≤ scale) (hm : (m : ℝ) ≤ Real.exp (scale * a)) :
    ((p.eval m : ℕ) : ℝ) ≤ Real.exp ((((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ) * (scale + 1)) * a) := by
  have hExpOne : (1 : ℝ) ≤ Real.exp (scale * a) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hScale (zero_le_one.trans ha))
  have hExpTwo : (2 : ℝ) ≤ Real.exp a :=
    (show (2 : ℝ) ≤ a + 1 by linarith).trans (Real.add_one_le_exp _)
  have hmOne : (m : ℝ) + 1 ≤ Real.exp ((scale + 1) * a) := calc
    _ ≤ Real.exp (scale * a) + Real.exp (scale * a) := add_le_add hm hExpOne
    _ = 2 * Real.exp (scale * a) := by ring
    _ ≤ Real.exp a * Real.exp (scale * a) :=
      mul_le_mul_of_nonneg_right hExpTwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hCoeff : ((p.eval 1 : ℕ) : ℝ) ≤ Real.exp (((p.eval 1 : ℕ) : ℝ) * a) := by
    have hc : 0 ≤ ((p.eval 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_right hc ha).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hPoly : ((p.eval m : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ p.natDegree := by
    exact_mod_cast natPolynomial_eval_le_monomial p m
  calc
    _ ≤ ((p.eval 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ p.natDegree := hPoly
    _ ≤ Real.exp (((p.eval 1 : ℕ) : ℝ) * a) *
        (Real.exp ((scale + 1) * a)) ^ p.natDegree := by
      exact mul_le_mul hCoeff (pow_le_pow_left₀ (by positivity) hmOne _) (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- In particular, the quadratic security scale is preserved by a
fixed polynomial bound. -/
theorem natPolynomial_eval_le_exp (p : Polynomial ℕ) {m μ : ℕ} {scale : ℝ}
    (hμ : 1 ≤ μ) (hScale : 0 ≤ scale) (hm : (m : ℝ) ≤ Real.exp (scale * (μ : ℝ)^2)) :
    ((p.eval m : ℕ) : ℝ) ≤
      Real.exp ((((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ) * (scale + 1)) * (μ : ℝ)^2) := by
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  exact natPolynomial_eval_le_exp_of_one_le p (by nlinarith : (1 : ℝ) ≤ (μ : ℝ)^2) hScale hm

end QSampVerif
