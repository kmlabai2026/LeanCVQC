import Theorems.Lem_QSampVerif_FiniteDyadicRounding

set_option autoImplicit false

namespace QSampVerif

open FiniteDyadicRounding
open scoped BigOperators

/-- The original marked experiment draws its Boolean mark and family index
independently. The empty family denotes its always-aborting choice. -/
noncomputable def sourceMarkCoin (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

noncomputable def sourceFamilyCoin {families : ℕ} (coeff : Fin families → ℝ) (C : ℝ) : Option (Fin families) → ℝ
  | none => 1 - ∑ i, |coeff i| / C
  | some i => |coeff i| / C

theorem sourceMarkCoin_nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∀ b, 0 ≤ sourceMarkCoin r b := by
  intro b
  cases b <;> simp [sourceMarkCoin, h0, sub_nonneg.mpr h1]

theorem sourceMarkCoin_sum (r : ℝ) : ∑ b, sourceMarkCoin r b = 1 := by
  rw [Fintype.sum_bool]
  simp [sourceMarkCoin]

theorem sourceFamilyCoin_nonneg {families : ℕ} (coeff : Fin families → ℝ) (C : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) : ∀ f, 0 ≤ sourceFamilyCoin coeff C f := by
  intro f
  cases f with
  | none =>
    rw [sourceFamilyCoin, ← Finset.sum_div]
    exact sub_nonneg.mpr ((div_le_one hC).mpr hCoeff)
  | some f =>
    exact div_nonneg (abs_nonneg _) hC.le

theorem sourceFamilyCoin_sum {families : ℕ} (coeff : Fin families → ℝ) (C : ℝ) :
    ∑ f, sourceFamilyCoin coeff C f = 1 := by
  rw [Fintype.sum_option]
  simp only [sourceFamilyCoin]
  ring

/-- The marked tape uses two independent dyadic draws per retained position. -/
noncomputable def sourceMarkLaw {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ)
    (a : Bool × Option (Fin families)) : ℝ :=
  sourceMarkCoin r a.1 * sourceFamilyCoin coeff C a.2

noncomputable def sourceMarkRounded {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ) (bits : ℕ)
    (a : Bool × Option (Fin families)) : ℝ :=
  law (2 ^ bits) (sourceMarkCoin r) false a.1 * law (2 ^ bits) (sourceFamilyCoin coeff C) none a.2

theorem sourceMarkRounded_tv_le {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (bits : ℕ) :
    finiteTvDist (sourceMarkLaw coeff C r) (sourceMarkRounded coeff C r bits) ≤
      ((families + 1 : ℕ) : ℝ) / (2 ^ bits : ℕ) := by
  have hM := sourceMarkCoin_nonneg r hr₀ hr₁
  have hF := sourceFamilyCoin_nonneg coeff C hC hCoeff
  have hMS := sourceMarkCoin_sum r
  have hFS := sourceFamilyCoin_sum coeff C
  have hPow : 0 < 2 ^ bits := by positivity
  have hRounding := finiteTvDist_product_le (sourceMarkCoin r) (law (2 ^ bits) (sourceMarkCoin r) false)
    (sourceFamilyCoin coeff C) (law (2 ^ bits) (sourceFamilyCoin coeff C) none)
    (law_nonneg _ _ _) hF (law_sum _ hPow _ _ hM hMS) hFS
  have hMark := finiteTvDist_law_le _ hPow (sourceMarkCoin r) false hM hMS
  have hFamily := finiteTvDist_law_le _ hPow (sourceFamilyCoin coeff C) none hF hFS
  have hMarkCount : ((Finset.univ : Finset Bool).erase false).card = 1 := by decide
  have hFamilyCount : ((Finset.univ : Finset (Option (Fin families))).erase none).card = families := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ none), Fintype.card_option]
  change finiteTvDist (sourceMarkLaw coeff C r) (sourceMarkRounded coeff C r bits) ≤ _ at hRounding ⊢
  refine hRounding.trans ?_
  rw [hMarkCount, Nat.cast_one] at hMark
  rw [hFamilyCount] at hFamily
  calc
    _ ≤ (1 : ℝ) / (2 ^ bits : ℕ) + (families : ℝ) / (2 ^ bits : ℕ) := add_le_add hMark hFamily
    _ = _ := by rw [Nat.cast_succ]; ring

theorem sourceMarkLaw_nonneg {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∀ z, 0 ≤ sourceMarkLaw coeff C r z :=
  fun z => mul_nonneg (sourceMarkCoin_nonneg r hr₀ hr₁ z.1) (sourceFamilyCoin_nonneg coeff C hC hCoeff z.2)

theorem sourceMarkRounded_nonneg {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ) (bits : ℕ) :
    ∀ z, 0 ≤ sourceMarkRounded coeff C r bits z :=
  fun _ => mul_nonneg (law_nonneg _ _ _ _) (law_nonneg _ _ _ _)

theorem sourceMarkLaw_sum {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ) :
    ∑ z, sourceMarkLaw coeff C r z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sourceMarkLaw, ← Finset.mul_sum, sourceMarkCoin_sum, sourceFamilyCoin_sum, mul_one]

theorem sourceMarkRounded_sum {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (bits : ℕ) :
    ∑ z, sourceMarkRounded coeff C r bits z = 1 := by
  have hPos : 0 < 2 ^ bits := by positivity
  rw [Fintype.sum_prod_type]
  simp only [sourceMarkRounded, ← Finset.mul_sum,
    law_sum _ hPos _ _ (sourceMarkCoin_nonneg r hr₀ hr₁) (sourceMarkCoin_sum r),
    law_sum _ hPos _ _ (sourceFamilyCoin_nonneg coeff C hC hCoeff) (sourceFamilyCoin_sum coeff C), mul_one]

/-- The terminal TV price of implementing the mathematical marked tape
with fair bits, including every reachable counter and raw quantum report. -/
theorem sourceMarkRuntime_tv_le {output : Type*} [Fintype output]
    (nFamilies : ℕ) (coeff : Fin nFamilies → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (bits K : ℕ)
    (experiment : (Fin K → Bool × Option (Fin nFamilies)) → output → ℝ)
    (hExp : ∀ x y, 0 ≤ experiment x y) (hNorm : ∀ x, ∑ y, experiment x y = 1) :
    finiteTvDist
      (applyFiniteKernel (fun x : Fin K → Bool × Option (Fin nFamilies) => ∏ j, sourceMarkLaw coeff C r (x j)) experiment)
      (applyFiniteKernel (fun x : Fin K → Bool × Option (Fin nFamilies) => ∏ j, sourceMarkRounded coeff C r bits (x j)) experiment) ≤
      ((K * (nFamilies + 1) : ℕ) : ℝ) / (2 ^ bits : ℕ) := by
  let μ := sourceMarkLaw coeff C r
  let ν := sourceMarkRounded coeff C r bits
  have hμ := sourceMarkLaw_nonneg coeff C r hC hCoeff hr₀ hr₁
  have hν := sourceMarkRounded_nonneg coeff C r bits
  have hμN := sourceMarkLaw_sum coeff C r
  have hνN := sourceMarkRounded_sum coeff C r hC hCoeff hr₀ hr₁ bits
  apply (finiteTvDist_applyFiniteKernel_le _ _ _ hExp hNorm).trans
  apply (finiteTvDist_iid_le μ ν hμ hν hμN hνN K).trans
  rw [Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sourceMarkRounded_tv_le coeff C r hC hCoeff hr₀ hr₁ bits) (by positivity)

/-- Enough bits to put the marked-tape simulation below a prescribed
strictly positive unconditional statistical error. -/
noncomputable def sourceMarkPrecision (K families : ℕ) (target : ℝ) : ℕ :=
  ⌈Real.log (max 1 (((K * (families + 1) : ℕ) : ℝ) / target)) / Real.log 2⌉₊

theorem sourceMarkPrecision_sufficient (K families : ℕ) (target : ℝ) (hTarget : 0 < target) :
    ((K * (families + 1) : ℕ) : ℝ) / (2 ^ sourceMarkPrecision K families target : ℕ) ≤ target := by
  let x := max 1 (((K * (families + 1) : ℕ) : ℝ) / target)
  let bits := sourceMarkPrecision K families target
  have hx₁ : 1 ≤ x := le_max_left ..
  have hx : 0 < x := by linarith
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBits : Real.log x / Real.log 2 ≤ (bits : ℝ) := Nat.le_ceil _
  have hExp := Real.exp_le_exp.mpr ((div_le_iff₀ hLog).mp hBits)
  rw [Real.exp_log hx, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_natCast] at hExp
  push_cast
  have hNonneg : (0 : ℝ) < 2 ^ bits := by positivity
  apply (div_le_iff₀ hNonneg).mpr
  have hs : ((K * (families + 1) : ℕ) : ℝ) / target ≤ 2 ^ bits := (le_max_right ..).trans hExp
  simpa only [Nat.cast_mul, Nat.cast_succ, mul_comm] using (div_le_iff₀ hTarget).mp hs

/-- The required seed length grows logarithmically in the inverse simulation
error and the number of draws and families. -/
theorem sourceMarkPrecision_le (K families : ℕ) (target : ℝ) :
    (sourceMarkPrecision K families target : ℝ) ≤
      Real.log (max 1 (((K * (families + 1) : ℕ) : ℝ) / target)) / Real.log 2 + 1 := by
  have hLog : 0 ≤ Real.log (max 1 (((K * (families + 1) : ℕ) : ℝ) / target)) :=
    Real.log_nonneg (le_max_left ..)
  exact (Nat.ceil_lt_add_one (div_nonneg hLog (Real.log_pos (by norm_num)).le)).le

private theorem iidKernel_sum {A B : Type*} [Fintype A] [Fintype B] (K : ℕ)
    (law : A → ℝ) (experiment : (Fin K → A) → B → ℝ)
    (hLaw : ∑ a, law a = 1) (hNorm : ∀ x, ∑ b, experiment x b = 1) :
    ∑ b, applyFiniteKernel (fun w : Fin K → A => ∏ j, law (w j)) experiment b = 1 := by
  unfold applyFiniteKernel
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hNorm, mul_one]
  rw [← Fintype.prod_sum]
  simp [hLaw]

/-- If an original counter event has mass at least (gamma), the rounded
source simulation preserves its probability up to (gammazeta/4).
The normalized conditional effect loses at most (zeta/2), leaving the
other half of the error allowance for the first-success fallback. -/
theorem sourceMarkRuntime_conditional_le {B : Type*} [Fintype B] {families : ℕ}
    (coeff : Fin families → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (K : ℕ)
    (experiment : (Fin K → Bool × Option (Fin families)) → B → ℝ)
    (hExp : ∀ x y, 0 ≤ experiment x y) (hNorm : ∀ x, ∑ y, experiment x y = 1)
    (event : B → Bool) (f : B → ℝ) (hf₀ : ∀ y, 0 ≤ f y) (hf₁ : ∀ y, f y ≤ 1)
    (γ ζ : ℝ) (hγ : 0 < γ) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hCommon : γ ≤ eventMass
      (applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, sourceMarkLaw coeff C r (w j))
        experiment) event) :
    let μ := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, sourceMarkLaw coeff C r (w j))
      experiment
    let δ := γ * ζ / 4
    let bits := sourceMarkPrecision K families δ
    let ν := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) =>
      ∏ j, sourceMarkRounded coeff C r bits (w j)) experiment
    γ - δ ≤ eventMass ν event ∧
      |eventEffect μ event f / eventMass μ event - eventEffect ν event f / eventMass ν event| ≤ ζ / 2 := by
  let δ := γ * ζ / 4
  let bits := sourceMarkPrecision K families δ
  let P := sourceMarkLaw coeff C r
  let Q := sourceMarkRounded coeff C r bits
  let μ := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, P (w j)) experiment
  let ν := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, Q (w j)) experiment
  have hδ₀ : 0 < δ := by dsimp only [δ]; positivity
  have hδSmall : δ < γ := by
    have h := mul_le_mul_of_nonneg_left hζ₁ hγ.le
    dsimp only [δ]
    linarith
  have hTV : finiteTvDist μ ν ≤ δ :=
    (sourceMarkRuntime_tv_le families coeff C r hC hCoeff hr₀ hr₁ bits K experiment hExp hNorm).trans
      (sourceMarkPrecision_sufficient K families δ hδ₀)
  have hMassμ := iidKernel_sum K P experiment (sourceMarkLaw_sum coeff C r) hNorm
  have hMassν := iidKernel_sum K Q experiment (sourceMarkRounded_sum coeff C r hC hCoeff hr₀ hr₁ bits) hNorm
  have hNonnegν (y : B) : 0 ≤ ν y := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => sourceMarkRounded_nonneg coeff C r bits (w j)) (hExp _ _)
  have hCond := conditionalEffect_error_le μ ν f event γ δ hMassμ hMassν hNonnegν hf₀ hf₁ hγ hCommon hTV hδSmall
  change γ - δ ≤ eventMass ν event ∧
    |eventEffect μ event f / eventMass μ event - eventEffect ν event f / eventMass ν event| ≤ ζ / 2
  refine ⟨hCond.1, hCond.2.trans ?_⟩
  unfold δ
  apply le_of_eq
  field_simp [hγ.ne']
  norm_num

end QSampVerif
