import Theorems.Lem_QSampVerif_HNNativePhysicalFailure
import Theorems.Lem_QSampVerif_NativePrefixPhysicalConditioning

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes

noncomputable def physicalScoreSlack (bits : ℕ) (η : ℝ) : ℝ :=
  η / (24 * Real.sqrt 2) + ((2 : ℝ) ^ bits)⁻¹

/-- Incorporate the win-probability slack into the affine failure bound,
so it remains valid even when the approximate score is above the optimum. -/
noncomputable def physicalDriftSlack (bits : ℕ) (η ζ : ℝ) : ℝ :=
  let a := physicalScoreSlack bits η
  let C := canonicalPreparationConstant
  a + C * (a + ((2 : ℝ) ^ bits)⁻¹ + η) + (1 + C) * ζ

/-- Convert the checked one-attempt estimate on the actual prepared state
to a drift bound for the normalized conditional counter process. -/
theorem physicalSourceConditionalDrift {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (active : Bool) (w bad η ζ r : ℝ)
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hr : 0 ≤ r)
    (hScore : sampledCliffordScore S κ L (bits + 120) first B ψ decode ≤
      (22 + Real.sqrt 2) / 24 + physicalScoreSlack bits η)
    (hFailure : physicalSourceFailure S κ L first B ψ decode anchor axes ≤
      canonicalPreparationConstant *
        (max ((22 + Real.sqrt 2) / 24 - sampledCliffordScore S κ L (bits + 120) first B ψ decode) 0 +
          ((2 : ℝ) ^ bits)⁻¹ + η))
    (hW : |w - sampledCliffordScore S κ L (bits + 120) first B ψ decode| ≤ ζ)
    (hBad : |bad - physicalSourceFailure S κ L first B ψ decode anchor axes| ≤ ζ) :
    let ω := (22 + Real.sqrt 2) / 24
    let ε := physicalDriftSlack bits η ζ
    w ≤ ω + ε ∧ (if active then r * bad else 0) ≤ r * canonicalPreparationConstant * (ω - w) + r * ε := by
  let W := sampledCliffordScore S κ L (bits + 120) first B ψ decode
  let P := physicalSourceFailure S κ L first B ψ decode anchor axes
  let ω := (22 + Real.sqrt 2) / 24
  let a := physicalScoreSlack bits η
  let C := canonicalPreparationConstant
  let h := a + C * (a + ((2 : ℝ) ^ bits)⁻¹ + η)
  have ha : 0 ≤ a := by unfold a physicalScoreSlack; positivity
  have hC : 0 ≤ C := by unfold C canonicalPreparationConstant; positivity
  have hC₀ : 0 ≤ C * (((2 : ℝ) ^ bits)⁻¹ + η) := by positivity
  have hCore : 0 ≤ C * (a + ((2 : ℝ) ^ bits)⁻¹ + η) := by positivity
  have hSlack : max a (C * a) ≤ h := max_le
    (le_add_of_nonneg_right hCore)
    (by dsimp only [h]; nlinarith only [ha, hC₀])
  have hGap : max (ω - W) 0 ≤ ω - W + a := by
    apply max_le
    · linarith
    · change W ≤ ω + a at hScore
      linarith
  have hAff : P ≤ C * (ω - W) + h := calc
    _ ≤ C * (max (ω - W) 0 + ((2 : ℝ) ^ bits)⁻¹ + η) := hFailure
    _ ≤ C * (ω - W + a + ((2 : ℝ) ^ bits)⁻¹ + η) := by gcongr
    _ ≤ _ := by dsimp only [h]; nlinarith only [ha]
  exact source_conditional_rate_bounds active w W bad P ω C a h ζ r hC hζ hr hSlack hScore hAff hW hBad

/-- An exact conditional experiment is compared with the no-advice native
repeated prefix. The two effect values give the local test and bad keep rates. -/
theorem physicalPrefixConditionalDrift {n k d : ℕ} (S : QFHEScheme) (κ L bits reps : ℕ)
    (first B : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (active : Bool)
    (payload : Fin k ↪ Fin d) (event : Fin d) (hSep : ∀ j, payload j ≠ event)
    (program : Layered d) (win failure : Matrix (Qubits k) (Qubits k) ℂ)
    (η γ ζ r : ℝ) (hη : 0 ≤ η) (hγ : 0 < γ) (hζ : 0 < ζ) (hr : 0 ≤ r)
    (hEvent : γ ≤ eventProbability event (runLayered program (zeroState d)))
    (hRepeats : Real.log (1 / ζ) / γ ≤ reps)
    (hEffectCond : ∀ M ∈ ({win, failure} : Set (Matrix (Qubits k) (Qubits k) ℂ)),
      conditionalEffect payload event (runLayered program (zeroState d)) M ∈ Set.Icc 0 1)
    (hEffectFallback : ∀ M ∈ ({win, failure} : Set (Matrix (Qubits k) (Qubits k) ℂ)),
      (fallbackEffect M).re ∈ Set.Icc 0 1)
    (hWin : circuitEffect reps payload event hSep program win =
      sampledCliffordScore S κ L (bits + 120) first B ψ decode)
    (hFail : circuitEffect reps payload event hSep program failure =
      physicalSourceFailure S κ L first B ψ decode anchor axes)
    (hScore : sampledCliffordScore S κ L (bits + 120) first B ψ decode ≤
      (22 + Real.sqrt 2) / 24 + physicalScoreSlack bits η)
    (hFailure : sourceAttemptFailure S κ L first B ψ decode anchor axes ≤
      canonicalPreparationConstant *
        (max ((22 + Real.sqrt 2) / 24 - sampledCliffordScore S κ L (bits + 120) first B ψ decode) 0 +
          ((2 : ℝ) ^ bits)⁻¹ + η)) :
    let ω := (22 + Real.sqrt 2) / 24
    let ε := physicalDriftSlack bits η ζ
    let w := conditionalEffect payload event (runLayered program (zeroState d)) win
    let bad := conditionalEffect payload event (runLayered program (zeroState d)) failure
    w ≤ ω + ε ∧ (if active then r * bad else 0) ≤ r * canonicalPreparationConstant * (ω - w) + r * ε := by
  have hDrift (M : Matrix (Qubits k) (Qubits k) ℂ) (hM : M ∈ ({win, failure} : Set _)) :
      |conditionalEffect payload event (runLayered program (zeroState d)) M -
        circuitEffect reps payload event hSep program M| ≤ ζ := by
    rw [abs_sub_comm]
    exact circuit_effect_error reps payload event hSep program M γ ζ hγ hζ hEvent hRepeats
      (hEffectCond M hM) (hEffectFallback M hM)
  have hW := hDrift win (by simp)
  have hB := hDrift failure (by simp)
  rw [hWin] at hW
  rw [hFail] at hB
  apply physicalSourceConditionalDrift S κ L bits first B ψ decode anchor axes active _ _ η ζ r
    hη hζ.le hr hScore _ hW hB
  simpa only [physicalSourceFailure_eq] using hFailure

end QSampVerif.HNTest.NativeLabel
