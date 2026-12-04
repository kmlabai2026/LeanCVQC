import Theorems.Lem_QSampVerif_HNSourceResourcePolynomial
import Theorems.Lem_QSampVerif_SubexponentialSecurityScale

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- A single polynomial security parameter supplies the three literal source
hiding estimates and leaves room for an exponential quadratic loss factor.
The simulation bound includes the local strategy and the public depth input. -/
def SourceHidingAtPower (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ (selectorCap : ℕ) (simulation loss : ℝ), 0 ≤ simulation →
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      let κ := μ ^ b
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)) ∧
      (∀ L, S.CorrectWithin κ L (Real.exp (simulation * (μ : ℝ)^2)) (η μ)) ∧
      ∀ {n : ℕ} (L : ℕ) (first second : RoundStep n) (prep : Layered n)
        (k differenceGates combinationGates m : ℕ),
        sourceLocalSize first second prep differenceGates combinationGates ≤ m →
        κ + L ≤ m → k ≤ selectorCap →
        (m : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
        CliffordChshHiding S κ L first second (runLayered prep (zeroState n)) (η μ) ∧
          SourceDifferenceHiding S κ L first prep differenceGates (η μ) ∧
          SourceCombinationHiding S κ L first prep k combinationGates (η μ)

theorem sourceHiding_of_powerSecurity {S : QFHEScheme} (hS : S.Efficient) {b : ℕ} {η : ℕ → ℝ}
    (hSecure : QFHEPowerSecurity S b η) :
    SourceHidingAtPower S b η := by
  obtain ⟨keyCap, cipherCap, hHiding⟩ := sourceHiding_of_indcpa hS
  intro selectorCap simulation loss hSimulation
  let p := sourceHidingCapsPolynomial keyCap cipherCap selectorCap
  let a := ((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ) * (simulation + 1)
  let budget := max simulation a
  obtain ⟨μ₀, hThreshold⟩ := hSecure budget loss
  refine ⟨max 1 μ₀, fun μ hμ => ?_⟩
  have hPos : 1 ≤ μ := (le_max_left _ _).trans hμ
  obtain ⟨hAdversary, hCorrect, hLoss⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  have hSimBudget :
      Real.exp (simulation * (μ : ℝ)^2) ≤ Real.exp (budget * (μ : ℝ)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hPolynomialBudget :
      Real.exp (a * (μ : ℝ)^2) ≤ Real.exp (budget * (μ : ℝ)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  refine ⟨hLoss, ?_, ?_⟩
  · intro L C hValid hDepth hSize
    exact hCorrect L C hValid hDepth (hSize.trans hSimBudget)
  · intro n L first second prep k differenceGates combinationGates m hLocal hScale hk hm
    have hResource := sourceHidingSizeBound_le_caps_polynomial first second prep keyCap cipherCap
      hLocal hScale hk
    have hPoly := (natPolynomial_eval_le_exp p hPos hSimulation hm).trans hPolynomialBudget
    exact hHiding (μ ^ b) L first second prep k differenceGates combinationGates
      (Real.exp (budget * (μ : ℝ)^2)) (η μ) ((Nat.cast_le.mpr hResource).trans hPoly) (hAdversary L)

/-- Choose one eventual security parameter for the source hiding estimates. -/
theorem sourceHiding_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧ SourceHidingAtPower S b η := by
  obtain ⟨b, η, hb, hη, hSecure⟩ := hS.powerSecurityWithLoss
  exact ⟨b, η, hb, hη, sourceHiding_of_powerSecurity hS.1 hSecure⟩

end QSampVerif.HNTest
