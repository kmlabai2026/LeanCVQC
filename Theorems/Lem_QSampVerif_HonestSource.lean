import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false

namespace QSampVerif

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The paper's rounded attempt count provides the required mean keep count and
gives the explicit exponent for its honest score test. -/
theorem honestSource_attempt_inequalities (K d : ℕ) (L : ℝ) (hK : 0 < K) (hd : 0 < d)
    (hL : 0 < L) :
    let β := (d : ℝ) / K
    let q := β / (4 * L ^ 2)
    let δ := β / (16 * L)
    let N : ℕ := ⌈4 * (K : ℝ) / q⌉₊
    4 * (K : ℝ) ≤ q * N ∧ (d : ℝ) / 8 ≤ 2 * δ ^ 2 * N := by
  dsimp only
  let β := (d : ℝ) / K
  let q := β / (4 * L ^ 2)
  let δ := β / (16 * L)
  let N : ℕ := ⌈4 * (K : ℝ) / q⌉₊
  change 4 * (K : ℝ) ≤ q * N ∧ (d : ℝ) / 8 ≤ 2 * δ ^ 2 * N
  have hβ : 0 < β := by positivity
  have hq : 0 < q := by positivity
  have hKN : 4 * (K : ℝ) ≤ q * N := by
    simpa only [mul_comm (q : ℝ) (N : ℝ)] using
      (div_le_iff₀ hq).mp (Nat.le_ceil (4 * (K : ℝ) / q))
  refine ⟨hKN, ?_⟩
  have hEq : 2 * δ ^ 2 = β * q / 32 := by
    dsimp [δ, q]
    field_simp
    ring
  rw [hEq, show (β * q / 32) * (N : ℝ) = (β / 32) * (q * N) by ring]
  have hProd := mul_le_mul_of_nonneg_left hKN (by positivity : 0 ≤ β / 32)
  refine le_trans ?_ hProd
  rw [show β / 32 * (4 * (K : ℝ)) = d / 8 by dsimp [β]; field_simp; ring]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The honest test deficit is a sum of independent centered increments of range length
at most one. Apply Hoeffding's inequality with the paper's threshold. -/
theorem honestSource_score_tail (N : ℕ) (D : Fin N → Ω → ℝ) (ω δ : ℝ)
    (hδ : 0 ≤ δ) (hN : 0 < N) (hIndependent : iIndepFun D μ)
    (hMeas : ∀ i, AEMeasurable (D i) μ)
    (hRange : ∀ i, ∀ᵐ x ∂μ, D i x ∈ Set.Icc (ω - 1) ω)
    (hMean : ∀ i, ∫ x, D i x ∂μ = 0) :
    μ.real {x | δ * N < ∑ i, D i x} ≤ Real.exp (-(2 * δ ^ 2 * N)) := by
  have hSG (i : Fin N) : HasSubgaussianMGF (D i) (1 / 4 : ℝ≥0) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hMeas i) (hRange i) (hMean i)
    rw [show ω - (ω - 1) = 1 by ring] at h
    convert h using 1
    norm_num
  have hBound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndependent
    (c := fun _ => 1 / 4) (s := Finset.univ) (fun i _ => hSG i)
    (ε := δ * (N : ℝ)) (mul_nonneg hδ (Nat.cast_nonneg _))
  have hSubset : {x | δ * (N : ℝ) < ∑ i, D i x} ⊆ {x | δ * (N : ℝ) ≤ ∑ i, D i x} :=
    fun x hx => show δ * (N : ℝ) ≤ ∑ i, D i x from le_of_lt (Set.mem_ofPred.mp hx)
  refine (measureReal_mono (μ := μ) hSubset (measure_ne_top _ _)).trans (hBound.trans_eq ?_)
  congr 1
  have hCast : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
  field_simp
  ring

/-- A keep shortage decays at the paper's Chernoff rate when the expected count is at
least four times the required count. -/
theorem honestSource_keep_tail (N K : ℕ) (B : Fin N → Ω → ℝ) (q : ℝ)
    (hq : q ∈ Set.Icc 0 1) (hCount : 4 * (K : ℝ) ≤ q * N)
    (hIndependent : iIndepFun B μ) (hMeas : ∀ i, AEMeasurable (B i) μ)
    (hBinary : ∀ i, ∀ᵐ x ∂μ, B i x = 0 ∨ B i x = 1)
    (hMean : ∀ i, ∫ x, B i x ∂μ = q) :
    μ.real {x | (∑ i, B i x) < (K : ℝ)} ≤ Real.exp (-(9 * (K : ℝ) / 8)) := by
  let θ : ℝ := -(3 / 4)
  have hRange (i : Fin N) : ∀ᵐ x ∂μ, B i x ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hBinary i] with x hx
    rcases hx with hx | hx <;> simp [hx]
  have hAll : ∀ᵐ x ∂μ, ∀ i, B i x ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hRange
  have hInt : Integrable (fun x => Real.exp (θ * ((∑ i : Fin N, B i) x))) μ := by
    apply integrable_exp_mul_of_mem_Icc
      (a := 0) (b := (N : ℝ))
    · exact Finset.aemeasurable_sum _ fun i _ => hMeas i
    · filter_upwards [hAll] with x hx
      rw [Finset.sum_apply]
      constructor
      · exact Finset.sum_nonneg fun i _ => (hx i).1
      · simpa using (Finset.sum_le_sum fun i _ => (hx i).2 :
          (∑ i : Fin N, B i x) ≤ ∑ _i : Fin N, (1 : ℝ))
  have hSmall : Real.exp θ ≤ 17 / 32 := by
    have hExp := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hExp' : (65 / 32 : ℝ) ≤ Real.exp (3 / 4) := by linarith
    change Real.exp (-(3 / 4 : ℝ)) ≤ _
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hMGF (i : Fin N) : mgf (B i) μ θ ≤ Real.exp (-(15 * q / 32)) := by
    have hIdent : (fun x => Real.exp (θ * B i x)) =ᵐ[μ]
        fun x => 1 + (Real.exp θ - 1) * B i x := by
      filter_upwards [hBinary i] with x hx
      rcases hx with hx | hx <;> simp [hx]
    rw [mgf, integral_congr_ae hIdent,
      integral_add (integrable_const _) ((Integrable.of_mem_Icc 0 1 (hMeas i) (hRange i)).const_mul _),
      integral_const, integral_const_mul, hMean]
    simp
    have hMul := mul_le_mul_of_nonneg_right (sub_le_sub_right hSmall 1) hq.1
    exact (show 1 + (Real.exp θ - 1) * q ≤ 1 + -(15 * q / 32) by linarith).trans
      (by simpa only [add_comm] using Real.add_one_le_exp (-(15 * q / 32)))
  have hMGFs : mgf (∑ i : Fin N, B i) μ θ ≤ Real.exp (-(15 * q * N / 32)) := by
    rw [hIndependent.mgf_sum₀ hMeas]
    calc
      _ ≤ ∏ _i : Fin N, Real.exp (-(15 * q / 32)) := by
        apply Finset.prod_le_prod
        · intro i _
          exact mgf_nonneg
        · intro i _
          exact hMGF i
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        ring
  have hTail := measure_le_le_exp_mul_mgf (μ := μ) (X := ∑ i : Fin N, B i)
    (K : ℝ) (by norm_num [θ] : θ ≤ 0) hInt
  simp only [Finset.sum_apply] at hTail
  have hSubset : {x | (∑ i, B i x) < (K : ℝ)} ⊆ {x | (∑ i, B i x) ≤ (K : ℝ)} :=
    fun x hx => show (∑ i, B i x) ≤ (K : ℝ) from le_of_lt (Set.mem_ofPred.mp hx)
  calc
    _ ≤ Real.exp (-θ * K) * mgf (∑ i : Fin N, B i) μ θ :=
      (measureReal_mono (μ := μ) hSubset (measure_ne_top _ _)).trans hTail
    _ ≤ Real.exp (-θ * K) * Real.exp (-(15 * q * N / 32)) :=
      mul_le_mul_of_nonneg_left hMGFs (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp [θ]; linarith)

/-- Once the honest tag check always passes, rejection is contained in the union of
test-score failure and keep shortage. The two kinds of failure may be correlated. -/
theorem honestSource_reject_bound (N K d : ℕ) (D B : Fin N → Ω → ℝ) (ω δ q : ℝ)
    (hδ : 0 ≤ δ) (hN : 0 < N) (hq : q ∈ Set.Icc 0 1)
    (hAttempts : 4 * (K : ℝ) ≤ q * N ∧ (d : ℝ) / 8 ≤ 2 * δ ^ 2 * N)
    (hDIndependent : iIndepFun D μ) (hDMeas : ∀ i, AEMeasurable (D i) μ)
    (hDRange : ∀ i, ∀ᵐ x ∂μ, D i x ∈ Set.Icc (ω - 1) ω)
    (hDMean : ∀ i, ∫ x, D i x ∂μ = 0)
    (hBIndependent : iIndepFun B μ) (hBMeas : ∀ i, AEMeasurable (B i) μ)
    (hBBinary : ∀ i, ∀ᵐ x ∂μ, B i x = 0 ∨ B i x = 1)
    (hBMean : ∀ i, ∫ x, B i x ∂μ = q)
    (reject : Set Ω) (hReject : reject ⊆ {x | δ * N < ∑ i, D i x} ∪ {x | (∑ i, B i x) < (K : ℝ)}) :
    μ.real reject ≤ Real.exp (-(d : ℝ) / 8) + Real.exp (-(9 * (K : ℝ) / 8)) := by
  refine (measureReal_mono hReject (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add ?_ (honestSource_keep_tail μ N K B q hq hAttempts.1 hBIndependent hBMeas hBBinary hBMean)
  refine (honestSource_score_tail μ N D ω δ hδ hN hDIndependent hDMeas hDRange hDMean).trans ?_
  exact Real.exp_le_exp.mpr (by linarith [hAttempts.2])

end Probability

end QSampVerif
