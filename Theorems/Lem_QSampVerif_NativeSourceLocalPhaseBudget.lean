import Theorems.Lem_QSampVerif_NativeSourceLocalPolarization
import Theorems.Lem_QSampVerif_SourceSwitchSecurity

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800

namespace QSampVerif

open scoped Classical BigOperators

/-- Polarizing only the paired defect calls in a chronological complex
multilinear context leaves every other call unchanged. Each phase gets
one factor of modulus one. -/
theorem sourceSelected_localPhases {I : Type*} [DecidableEq I]
    {A : I → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module ℂ (A i)]
    (F : MultilinearMap ℂ A ℂ) (U : Finset I) (outside : ∀ i, A i)
    (phase : ∀ i, Fin 4 → A i) :
    F (fun i => if i ∈ U then ∑ z : Fin 4, zPhase z • phase i z else outside i) =
      ∑ z : (↥U → Fin 4), (∏ i : ↥U, zPhase (z i)) *
        F (fun i => if h : i ∈ U then phase i (z ⟨i,h⟩) else outside i) := by
  let P := F.domDomRestrict (fun i => i ∈ U) (fun i => outside i.val)
  change P (fun i => ∑ z : Fin 4, zPhase z • phase i.val z) = _
  rw [P.map_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact P.map_smul_univ (fun i => zPhase (z i)) (fun i => phase i.val (z i))

/-- When all chronological phase experiments are real, their uniform
ciphertext hiding bound transfers to the signed selected occurrence
with at most four experiments per additional paired defect. -/
theorem sourceSelected_localPhases_abs_le {I : Type*} [DecidableEq I]
    {A : I → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module ℂ (A i)]
    (F : MultilinearMap ℂ A ℂ) (U : Finset I) (outside : ∀ i, A i)
    (phase : ∀ i, Fin 4 → A i) (η : ℝ)
    (hReal : ∀ z : (↥U → Fin 4), let test := F (fun i => if h : i ∈ U then phase i (z ⟨i,h⟩) else outside i)
      test = (test.re : ℂ))
    (hTest : ∀ z : (↥U → Fin 4),
      |(F (fun i => if h : i ∈ U then phase i (z ⟨i,h⟩) else outside i)).re| ≤ η) :
    |(F (fun i => if i ∈ U then ∑ z : Fin 4, zPhase z • phase i z else outside i)).re| ≤ (4 : ℝ)^U.card*η := by
  rw [sourceSelected_localPhases F U outside phase]
  let test (z : ↥U → Fin 4) := F (fun i => if h : i ∈ U then phase i (z ⟨i,h⟩) else outside i)
  let term (z : ↥U → Fin 4) := (∏ i : ↥U, zPhase (z i))*test z
  change |(∑ z, term z).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hBound (z : ↥U → Fin 4) : ‖term z‖ ≤ η := by
    have hProd : ‖∏ i : ↥U, zPhase (z i)‖ = 1 := by simp only [norm_prod,norm_zPhase,Finset.prod_const_one]
    change ‖(∏ i : ↥U, zPhase (z i))*test z‖ ≤ η
    have hAt : test z = (↑(test z).re : ℂ) := hReal z
    rw [norm_mul,hProd,one_mul,hAt,Complex.norm_real]
    exact hTest z
  calc
    _ ≤ ∑ _ : ↥U → Fin 4, η := Finset.sum_le_sum fun z _ => hBound z
    _ = (4 : ℝ)^U.card*η := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_ofNat]

/-- The original correctness and CPA parameters absorb the extra
local phase choices at the paper's stopped cutoff. -/
theorem sourceLocalCpaSwitch_of_power {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ)
    (hSecurity : ∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget*(μ : ℝ)^2) →
        indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
      Real.exp (loss*(μ : ℝ)^2)*η μ ≤ Real.exp (-(μ : ℝ))) :
    ∀ (B budget : ℝ), ∃ μ₀ : ℕ, ∀ μ ≥ μ₀,
        (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget*(μ : ℝ)^2) →
          indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
        ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.exp (B*μ) →
          sourceCpaSwitchCoefficient K (8*μ)*(4 : ℝ)^(8*μ)*η μ ≤ Real.exp (-(μ : ℝ)) := by
  intro B budget
  obtain ⟨threshold,hThreshold⟩ := hSecurity budget (720+8*B)
  refine ⟨max 1 threshold,?_⟩
  intro μ hμ
  obtain ⟨hAdv,hLoss⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  refine ⟨hAdv,?_⟩
  intro K hK hGrid
  have hμN := (le_max_left 1 threshold).trans hμ
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμN
  have hTwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hFour : (4 : ℝ) ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTwo 2
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have hPhase : (4 : ℝ)^(8*μ) ≤ Real.exp (16*(μ : ℝ)^2) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hFour (8*μ)
    rw [← Real.exp_nat_mul] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    nlinarith
  have hCoeff := sourceCpaSwitchCoefficient_le μ K B hμN hK hGrid
  calc
    _ ≤ (Real.exp ((704+8*B)*(μ : ℝ)^2)*Real.exp (16*(μ : ℝ)^2))*η μ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hCoeff hPhase (by positivity) (by positivity)) (hη μ).le
    _ = Real.exp ((720+8*B)*(μ : ℝ)^2)*η μ := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ _ := hLoss

end QSampVerif
