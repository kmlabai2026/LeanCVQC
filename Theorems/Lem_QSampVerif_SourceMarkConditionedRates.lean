import Theorems.Lem_QSampVerif_SourceMarkDyadic

set_option autoImplicit false

namespace QSampVerif

open FiniteDyadicRounding

/-- The independent dyadic mark/family approximation transfers both
conditional rates used by the source drift proof. The next mark's exact
factor (r) stays outside the native conditional failure measurement. -/
theorem sourceMarkRuntime_conditionalRates_le {B : Type*} [Fintype B] {families : ℕ}
    (coeff : Fin families → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (K : ℕ)
    (experiment : (Fin K → Bool × Option (Fin families)) → B → ℝ)
    (hExp : ∀ x y, 0 ≤ experiment x y) (hNorm : ∀ x, ∑ y, experiment x y = 1)
    (event : B → Bool) (score bad : B → ℝ)
    (hScore₀ : ∀ y, 0 ≤ score y) (hScore₁ : ∀ y, score y ≤ 1)
    (hBad₀ : ∀ y, 0 ≤ bad y) (hBad₁ : ∀ y, bad y ≤ 1)
    (active : Bool) (γ ζ : ℝ) (hγ : 0 < γ) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hCommon : γ ≤ eventMass
      (applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, sourceMarkLaw coeff C r (w j))
        experiment) event) :
    let μ := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, sourceMarkLaw coeff C r (w j))
      experiment
    let bits := sourceMarkPrecision K families (γ * ζ / 4)
    let ν := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) =>
      ∏ j, sourceMarkRounded coeff C r bits (w j)) experiment
    let win (p : B → ℝ) := eventEffect p event score / eventMass p event
    let fail (p : B → ℝ) := if active then r * (eventEffect p event bad / eventMass p event) else 0
    γ / 2 ≤ eventMass ν event ∧ |win μ - win ν| ≤ ζ / 2 ∧ |fail μ - fail ν| ≤ r * (ζ / 2) := by
  have hWin := sourceMarkRuntime_conditional_le coeff C r hC hCoeff hr₀ hr₁ K experiment hExp hNorm event score
    hScore₀ hScore₁ γ ζ hγ hζ hζ₁ hCommon
  have hBad := sourceMarkRuntime_conditional_le coeff C r hC hCoeff hr₀ hr₁ K experiment hExp hNorm event bad
    hBad₀ hBad₁ γ ζ hγ hζ hζ₁ hCommon
  have hHalf : γ / 2 ≤ γ - γ * ζ / 4 := by
    have h := mul_le_mul_of_nonneg_left hζ₁ hγ.le
    linarith
  dsimp only at hWin hBad ⊢
  refine ⟨hHalf.trans hWin.1, hWin.2, ?_⟩
  cases active
  · simp
    positivity
  · simp only [if_true, ← mul_sub, abs_mul, abs_of_nonneg hr₀]
    exact mul_le_mul_of_nonneg_left hBad.2 hr₀

end QSampVerif
