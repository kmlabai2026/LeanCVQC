import Theorems.Lem_QSampVerif_HNNativeClassicalLabel
import Theorems.Lem_QSampVerif_HNNativeTwirlSubexponential

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The literal forced-axis experiments still give the exponentially small
source hiding residual when a new measured answer is reconstructed before
the physical distinguishing continuation. -/
theorem nativeClassicalSourceResidual_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧
      ∀ (simulation loss : ℝ), 0 ≤ simulation →
        ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
          let κ := μ ^ b
          Real.exp (loss * (μ : ℝ)^2) * (20 * η μ) ≤ Real.exp (-(μ : ℝ)) ∧
          ∀ {n : ℕ} (L : ℕ) (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
            (requested reference : SourceAxisRequest)
            (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (m : ℕ),
            nativeTwirlLocalSize first B prep (48771 + numInstr c) ≤ m →
            κ + L ≤ m →
            (m : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
            let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
            let ref := sourceDensity (preparationQuestion 9 reference)
            let Δ := (sourceDensity (preparationQuestion 9 requested) - ref) +
              ∑ i : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) i.val
                (ref - physicalRetainedForcedDensity S κ L first B prep anchor i)
            |nativeWordReadout c answer (classicalReconstruction requested Δ)| ≤ 20 * η μ := by
  obtain ⟨b, η, hb, hη, hWindow⟩ := nativeTwirlForcedResidual_of_subexp hS
  refine ⟨b, η, hb, hη, ?_⟩
  intro simulation loss hSimulation
  obtain ⟨μ₀, hμ₀⟩ := hWindow simulation loss hSimulation
  refine ⟨μ₀, fun μ hμ => ?_⟩
  obtain ⟨hLoss, hPhysical⟩ := hμ₀ μ hμ
  refine ⟨hLoss, ?_⟩
  intro n L first B prep anchor requested reference c answer m hLocal hκ hm
  dsimp only
  apply classicalReconstruction_acceptance_abs_le
  intro r
  have hSize := classicalReconstructionWord_size requested r c
  have hLocal' : nativeTwirlLocalSize first B prep (numInstr (classicalReconstructionWord requested r c)) ≤ m := by
    unfold nativeTwirlLocalSize at *
    omega
  exact (hPhysical L first B prep anchor (preparationQuestion 9 requested) (preparationQuestion 9 reference)
    (by change 0 ≤ 3; decide) (by change 0 ≤ 3; decide) _ answer m hLocal' hκ hm).1

end QSampVerif.HNTest.NativeLabel
