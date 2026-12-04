import Theorems.Lem_QSampVerif_HNNativeFailurePlacement

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes
open scoped Matrix

/-- The no-advice repeated conditioning circuit yields the actual conditional
win and marked bad-keep rates of any common native prefix event. -/
def NativePrefixDriftAtPower (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ (simulation loss : ℝ), 0 ≤ simulation →
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      let κ := μ ^ b
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)) ∧
      ∀ {k d : ℕ} (L bits reps : ℕ) (first B : RoundStep k)
        (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis)
        (payload : Fin k ↪ Fin d) (event : Fin d) (hSep : ∀ j, payload j ≠ event)
        (program : Layered d) (active : Bool) (γ ζ r : ℝ) (_hγ : 0 < γ)
        (_hζ : 0 < ζ) (_hr : 0 ≤ r) (m : ℕ),
        γ ≤ eventProbability event (runLayered program (zeroState d)) →
        Real.log (1 / ζ) / γ ≤ reps →
        κ + L ≤ m → (m : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
        let ℒ := onBanks reps payload event hSep
        let w := fallbackWire ℒ
        let A := placeSourceRound w first
        let C := placeSourceRound w B
        let prep := circuit ℒ program
        sourceLocalSize A C prep (mixedRigidityGateBudget C) (conjugationGateBudget C) ≤ m →
        let winEffect := sampledSourceWinEffect S κ L (bits + 120) first B decode
        let badEffect := physicalSourceBadEffect S κ L first B decode anchor axes
        let win := conditionalEffect payload event (runLayered program (zeroState d)) winEffect
        let fail := conditionalEffect payload event (runLayered program (zeroState d)) badEffect
        let ε := physicalDriftSlack bits (η μ) ζ
        let ω := (22 + Real.sqrt 2) / 24
        win ≤ ω + ε ∧
          (if active then r * fail else 0) ≤
            r * canonicalPreparationConstant * (ω - win) + r * ε

theorem nativePrefixConditionalDrift_of_powerSecurity {S : QFHEScheme} (hS : S.Efficient) {b : ℕ} {η : ℕ → ℝ}
    (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η) :
    NativePrefixDriftAtPower S b η := by
  have hWindow := sourceAttempt_of_powerSecurity hS hη hSecure
  intro simulation loss hSimulation
  obtain ⟨μ₀, hμ₀⟩ := hWindow simulation loss hSimulation
  refine ⟨μ₀, fun μ hμ => ?_⟩
  obtain ⟨hLoss, _, hTrial⟩ := hμ₀ μ hμ
  refine ⟨hLoss, ?_⟩
  intro k d L bits reps first B decode anchor axes payload event hSep program active γ ζ r
    hγ hζ hr m hEvent hRepeat hκ hm
  dsimp only
  intro hLocal
  let κ := μ ^ b
  let ℒ := onBanks reps payload event hSep
  let w := fallbackWire ℒ
  let A := placeSourceRound w first
  let C := placeSourceRound w B
  let prep := circuit ℒ program
  let input := runLayered prep (zeroState (width reps k d))
  let M := sampledSourceWinEffect S κ L (bits + 120) first B decode
  let N := physicalSourceBadEffect S κ L first B decode anchor axes
  obtain ⟨hWinUpper, hFailure⟩ := hTrial L bits A C prep decode anchor m hLocal hκ hm
  have hBounds (E : Matrix (Qubits k) (Qubits k) ℂ) (hE : E ∈ ({M, N} : Set _)) :
      conditionalEffect payload event (runLayered program (zeroState d)) E ∈ Set.Icc 0 1 ∧
        (fallbackEffect E).re ∈ Set.Icc 0 1 := by
    apply conditionalSourceEffect_bounds payload event hSep _ E (hγ.trans_le hEvent)
    intro state
    rcases Set.mem_insert_iff.mp hE with rfl | hE
    · exact sampledSourceWinEffect_bounds S κ L (bits + 120) first B decode state
    · obtain rfl : E = N := Set.mem_singleton_iff.mp hE
      exact physicalSourceBadEffect_bounds S κ L first B decode anchor axes state
  exact physicalPrefixConditionalDrift S κ L bits reps A C input decode anchor axes active
    payload event hSep program M N (η μ) γ ζ r (hη μ).le hγ hζ hr hEvent hRepeat
    (fun E hE => (hBounds E hE).1) (fun E hE => (hBounds E hE).2)
    (nativePrefix_circuitEffect_win reps payload event hSep program S κ L (bits + 120) first B decode)
    (nativePrefix_circuitEffect_failure reps payload event hSep program S κ L first B decode anchor axes)
    (by simpa only [physicalScoreSlack, add_assoc] using hWinUpper) (hFailure axes)

/-- Choose one eventual security parameter for the native prefix drift estimate. -/
theorem nativePrefixConditionalDrift_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧ NativePrefixDriftAtPower S b η := by
  obtain ⟨b, η, hb, hη, hSecure⟩ := hS.powerSecurityWithLoss
  exact ⟨b, η, hb, hη, nativePrefixConditionalDrift_of_powerSecurity hS.1 hη hSecure⟩

end QSampVerif.HNTest.NativeLabel
