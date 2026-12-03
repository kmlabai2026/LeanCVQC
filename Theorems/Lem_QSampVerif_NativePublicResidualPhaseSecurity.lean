import Theorems.Lem_QSampVerif_NativePublicResidualSubexponentialBudget
import Theorems.Lem_QSampVerif_NativeSourceLocalPhaseBudget

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- Use the same correctness and CPA parameters for the physical
selected tests and their original chronological phase choices. -/
theorem nativePublicResidualSecurity_of_localPower {S : QFHEScheme} (hS : S.Efficient)
    {b : ℕ} {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ)
    (hSecurity : ∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget*(μ : ℝ)^2) →
        indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
      Real.exp (loss*(μ : ℝ)^2)*η μ ≤ Real.exp (-(μ : ℝ))) :
    ∃ key cipher : Polynomial ℕ, NativePublicResidualSecurityWith S b η key cipher
      (fun μ K => sourceCpaSwitchCoefficient K (8*μ)*(4 : ℝ)^(8*μ)) :=
  nativePublicResidualSecurity_of_switch hS (sourceLocalCpaSwitch_of_power hη hSecurity)

end QSampVerif.HNTest.NativeLabel
