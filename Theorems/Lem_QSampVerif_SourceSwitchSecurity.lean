import Theorems.Lem_QSampVerif_SourceSwitchCoefficients
import Theorems.Lem_QSampVerif_SubexponentialSecurityScale

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 900000

namespace QSampVerif

/-- A common coefficient for forward switches through the stopped cutoff
and reverse switches in the retained low expression. Each direction uses
at most 320 times the single-challenge advantage per weighted comparison. -/
noncomputable def sourceCpaSwitchCoefficient (K d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), (K.choose j : ℝ) * (j : ℝ) * (63 : ℝ)^(j-1) * 640

theorem sourceCpaSwitchCoefficient_nonneg (K d : ℕ) : 0 ≤ sourceCpaSwitchCoefficient K d := by
  unfold sourceCpaSwitchCoefficient
  positivity

/-- The exact binomial coefficient in the cryptographic error has
quadratic exponential overhead at the Section 14 cutoff. -/
theorem sourceCpaSwitchCoefficient_le (μ K : ℕ) (B : ℝ) (hμ : 1 ≤ μ) (hK : 1 ≤ K)
    (hGrid : (K : ℝ) ≤ Real.exp (B*μ)) :
    sourceCpaSwitchCoefficient K (8*μ) ≤ Real.exp ((704+8*B) * (μ : ℝ)^2) := by
  let d := 8*μ
  let base := (64 : ℝ) * K
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hdR : (d : ℝ) = 8*μ := by simp [d]
  have hBase : 1 ≤ base := by dsimp [base]; linarith
  have hTwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h64 : (64 : ℝ) ≤ Real.exp 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTwo 6
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have hBaseExp : base ≤ Real.exp (6+B*μ) := by
    rw [Real.exp_add]
    exact mul_le_mul h64 hGrid (by positivity) (by positivity)
  have hPow : base^d ≤ Real.exp ((6+B*μ)*d) := by
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hBaseExp d
  have hTerm (j : ℕ) (hj : j ∈ Finset.range (d+1)) :
      (K.choose j : ℝ) * (j : ℝ) * (63 : ℝ)^(j-1) * 640 ≤ (d : ℝ) * base^d * 640 := by
    have hJ : j ≤ d := by have h := Finset.mem_range.mp hj; omega
    have hJR : (j : ℝ) ≤ d := by exact_mod_cast hJ
    have hChoose : (K.choose j : ℝ) ≤ (K : ℝ)^j := by exact_mod_cast Nat.choose_le_pow K j
    have hPower : (63 : ℝ)^(j-1) ≤ (64 : ℝ)^j :=
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 63) (by norm_num) (j-1)).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    have hCore : (K.choose j : ℝ) * (63 : ℝ)^(j-1) ≤ base^d := by
      calc
        _ ≤ (K : ℝ)^j * (64 : ℝ)^j := mul_le_mul hChoose hPower (by positivity) (by positivity)
        _ = base^j := by simp only [base,mul_pow]; ring
        _ ≤ _ := pow_le_pow_right₀ hBase hJ
    calc
      _ = (j : ℝ) * ((K.choose j : ℝ) * (63 : ℝ)^(j-1)) * 640 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hJR hCore (by positivity) (by positivity)) (by norm_num)
  have hCount : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hD : (d : ℝ) ≤ Real.exp (d : ℝ) := (le_add_of_nonneg_right zero_le_one).trans hCount
  have h640 : (640 : ℝ) ≤ Real.exp 640 :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    sourceCpaSwitchCoefficient K d ≤ ∑ _ ∈ Finset.range (d+1), (d : ℝ) * base^d * 640 :=
      Finset.sum_le_sum hTerm
    _ = ((d : ℝ)+1) * ((d : ℝ) * base^d * 640) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ Real.exp (d : ℝ) * (Real.exp (d : ℝ) * Real.exp ((6+B*μ)*d) * Real.exp 640) := by
      apply mul_le_mul hCount _ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul hD hPow (by positivity) (by positivity)) h640 (by norm_num) (by positivity)
    _ = Real.exp ((d : ℝ) + ((d : ℝ)+(6+B*μ)*d+640)) := by simp only [Real.exp_add]
    _ ≤ _ := by
      rw [hdR]
      apply Real.exp_le_exp.mpr
      have hSq : (1 : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
      have hLin : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
      nlinarith only [hSq,hLin]

/-- The forward and reverse source-switch budgets with the cutoff term
counted only in the forward direction. -/
theorem sourceCpaSwitch_combined_le (K d : ℕ) (η : ℝ) (hη : 0 ≤ η) (forward reverse : ℝ)
    (hForward : |forward| ≤
      (∑ j ∈ Finset.range d, (K.choose j : ℝ) * (j : ℝ) * (63 : ℝ)^(j-1) * (320*η)) +
      (K.choose d : ℝ) * (d : ℝ) * (63 : ℝ)^(d-1) * (320*η))
    (hReverse : |reverse| ≤
      ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (j : ℝ) * (63 : ℝ)^(j-1) * (320*η)) :
    |forward| + |reverse| ≤ sourceCpaSwitchCoefficient K d * η := by
  let cost (j : ℕ) := (K.choose j : ℝ) * (j : ℝ) * (63 : ℝ)^(j-1) * (320*η)
  let low := ∑ j ∈ Finset.range d, cost j
  have hCut : 0 ≤ cost d := by dsimp [cost]; positivity
  have hCoeff : sourceCpaSwitchCoefficient K d * η = 2 * (low + cost d) := by
    unfold sourceCpaSwitchCoefficient
    rw [Finset.sum_mul,Finset.sum_range_succ, mul_add]
    congr 1
    · dsimp only [low]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by dsimp [cost]; ring)
    · dsimp [cost]
      ring
  change |forward| ≤ low + cost d at hForward
  change |reverse| ≤ low at hReverse
  rw [hCoeff]
  linarith

/-- The same QFHE parameters used for correctness absorb both
directions of the source switch over the permitted grids. -/
theorem sourceCpaSwitch_of_power {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ)
    (hSecurity : ∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget * (μ : ℝ)^2) →
        indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ))) :
    ∀ (B budget : ℝ), ∃ μ₀ : ℕ, ∀ μ ≥ μ₀,
        let σ := Real.exp (budget * (μ : ℝ)^2)
        (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ σ → indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
        ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.exp (B*μ) →
          sourceCpaSwitchCoefficient K (8*μ) * η μ ≤ Real.exp (-(μ : ℝ)) := by
  intro B budget
  obtain ⟨threshold,hThreshold⟩ := hSecurity budget (704+8*B)
  refine ⟨max 1 threshold,?_⟩
  intro μ hμ σ
  obtain ⟨hAdv,hBudget⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  refine ⟨hAdv,?_⟩
  intro K hK hGrid
  exact (mul_le_mul_of_nonneg_right (sourceCpaSwitchCoefficient_le μ K B
    ((le_max_left _ _).trans hμ) hK hGrid) (hη μ).le).trans hBudget

/-- One polynomial security parameter absorbs the complete forward and
reverse source-switch coefficients uniformly over the permitted grid sizes. -/
theorem sourceCpaSwitch_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧
      ∀ (B budget : ℝ), ∃ μ₀ : ℕ, ∀ μ ≥ μ₀,
        let σ := Real.exp (budget * (μ : ℝ)^2)
        (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ σ → indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
        ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.exp (B*μ) →
          sourceCpaSwitchCoefficient K (8*μ) * η μ ≤ Real.exp (-(μ : ℝ)) := by
  obtain ⟨b,η,hb,hη,hA⟩ := hS.powerSecurityWithLoss
  refine ⟨b,η,hb,hη,sourceCpaSwitch_of_power hη ?_⟩
  intro budget loss
  obtain ⟨threshold,hThreshold⟩ := hA budget loss
  exact ⟨threshold,fun μ hμ => ⟨(hThreshold μ hμ).1,(hThreshold μ hμ).2.2⟩⟩

end QSampVerif
