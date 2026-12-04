import Theorems.Lem_QSampVerif_HNSourceSubexponential
import Theorems.Lem_QSampVerif_HNExtractedPreparation
import Theorems.Lem_QSampVerif_HNShortReadout
import Theorems.Lem_QSampVerif_HNPreparationDeficit

set_option autoImplicit false
set_option maxRecDepth 5000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped BigOperators Matrix

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) :=
  inferInstanceAs (DecidableEq ((Fin k → ZMod 2) × A))

/-- Every continuation used by the one-attempt rigidity proof has a linear
allowance in the prover's original circuit and report sizes. -/
theorem sourceAttemptLocalSize_le {n : ℕ} (first second : RoundStep n) (prep : Layered n) :
    sourceLocalSize first second prep (mixedRigidityGateBudget second) (conjugationGateBudget second) ≤
      825 * (n + first.inW.length + first.outW.length + numInstr first.circ +
        numInstr second.circ + second.outW.length + numInstr prep) + 138 := by
  unfold sourceLocalSize mixedRigidityGateBudget rigidityGateBudget groupProductGateBudget
    largeConjugationGateBudget mixedNormalGateBudget conjugationGateBudget largeParityGateBudget
    magicSquareGateBudget parityFactorBudget
  omega

/-- Actual encrypted preparation weight rejected by the flag-controlled projector. -/
noncomputable def sourceAttemptFailure {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) : ℝ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q ψ
  let V := sourcePreparationIsometry second anchor
  let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
  ∑ r, sourceExtractionBranchFailure axes (preparationBits (label r))
    (ChartWord 9 × MinusBasis 9 (Qubits n)) (V *ᵥ φ r)

private theorem sourceExtractionBranchFailure_le {k : ℕ} (axes : Fin k → Axis) (bits : Qubits k)
    (M : Type*) [Fintype M] [DecidableEq M] (ψ : Qubits k × (Bool × M) → ℂ) :
    sourceExtractionBranchFailure axes bits M ψ ≤ bornWeight ψ := by
  rw [sourceExtractionBranchFailure_bornWeight]
  apply bornWeight_projection_le
  · simp [sourceExtractionComplement, sourceExtractionProjector_hermitian]
  · simp only [sourceExtractionComplement, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      sourceExtractionProjector_idempotent, sub_self, sub_zero]

private theorem sourceAttemptFailure_le_mass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) :
    sourceAttemptFailure S κ L first second ψ decode anchor axes ≤ bornWeight ψ := by
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q ψ
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let V := sourcePreparationIsometry second anchor
  let label (r : R) := decodedLabel S κ L ℓ r q decode
  let M := ChartWord 9 × MinusBasis 9 (Qubits n)
  have hAt (r : R) : sourceExtractionBranchFailure axes (preparationBits (label r)) M (V *ᵥ φ r) ≤
      bornWeight (φ r) :=
    (sourceExtractionBranchFailure_le axes (preparationBits (label r)) M (V *ᵥ φ r)).trans_eq
      (bornWeight_isometry V (sourcePreparationIsometry_isometry second anchor) (φ r))
  calc
    _ ≤ ∑ r, bornWeight (φ r) := Finset.sum_le_sum fun r _ => hAt r
    _ = _ := compiledCHSHFirstState_sum S κ L ℓ first q ψ

private theorem sourceShortReadout_deficit {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep n) (ψ : QState n) (hMass : bornWeight ψ = 1)
    (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first second ψ decode)
    (hShort : second.outW.length < 9) :
    1 ≤ canonicalPreparationConstant * (ε + ((2 : ℝ)^bits)⁻¹ + η) := by
  have hUpper := sampledCliffordScore_short_readout S κ L bits first second ψ decode hShort
  rw [hMass, mul_one] at hUpper
  have hError : 1 / 2 ≤ ε + ((2 : ℝ)^bits)⁻¹ + η := by
    linarith [Real.sqrt_nonneg (2 : ℝ)]
  have hConstant : (2 : ℝ) ≤ canonicalPreparationConstant := by
    unfold canonicalPreparationConstant
    calc
      _ ≤ (10 : ℝ)^31 * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  calc
    _ = 2 * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul hConstant hError (by norm_num) (by linarith)

/-- Under subexponential QFHE, the actual encrypted source score and
preparation projection obey the two one-attempt estimates with one security
parameter. The trial's compiled preparation and continuation determine
the size used by the CPA reduction. -/
def SourceAttemptAtPower (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ (simulation loss : ℝ), 0 ≤ simulation →
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      let κ := μ ^ b
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)) ∧
      (∀ L, S.CorrectWithin κ L (Real.exp (simulation * (μ : ℝ)^2)) (η μ)) ∧
      ∀ {n : ℕ} (L bits : ℕ) (first second : RoundStep n) (prep : Layered n)
        (decode : RSPFirstDecoder) (anchor : Fin 9) (m : ℕ),
        sourceLocalSize first second prep (mixedRigidityGateBudget second) (conjugationGateBudget second) ≤ m →
        κ + L ≤ m →
        (m : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
        let ω := (22 + Real.sqrt 2) / 24
        let ψ := runLayered prep (zeroState n)
        let w := sampledCliffordScore S κ L (bits + 120) first second ψ decode
        w ≤ ω + η μ / (24 * Real.sqrt 2) + ((2 : ℝ)^bits)⁻¹ ∧
        ∀ axes : Fin 9 → Axis,
          sourceAttemptFailure S κ L first second ψ decode anchor axes ≤
            canonicalPreparationConstant * (max (ω - w) 0 + ((2 : ℝ)^bits)⁻¹ + η μ)

theorem sourceAttempt_of_powerSecurity {S : QFHEScheme} (hS : S.Efficient) {b : ℕ} {η : ℕ → ℝ}
    (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η) :
    SourceAttemptAtPower S b η := by
  have hTrials := sourceHiding_of_powerSecurity hS hSecure
  intro simulation loss hSimulation
  obtain ⟨μ₀, hRange⟩ := hTrials 3 simulation loss hSimulation
  refine ⟨μ₀, fun μ hμ => ?_⟩
  obtain ⟨hLoss, hCorrect, hHiding⟩ := hRange μ hμ
  refine ⟨hLoss, hCorrect, ?_⟩
  intro n L bits first second prep decode anchor m hLocal hScale hBudget
  let κ := μ ^ b
  let ψ := runLayered prep (zeroState n)
  let ω := (22 + Real.sqrt 2) / 24
  let w := sampledCliffordScore S κ L (bits + 120) first second ψ decode
  let ε := max (ω - w) 0
  have hε : 0 ≤ ε := le_max_right _ _
  have hScore : ω - ε ≤ w := by
    have h := le_max_left (ω - w) (0 : ℝ)
    change ω - w ≤ ε at h
    linarith
  have hMass : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  obtain ⟨hCHSH, hDifference, hCombination⟩ :=
    hHiding L first second prep 3 (mixedRigidityGateBudget second) (conjugationGateBudget second) m
      hLocal hScale le_rfl hBudget
  constructor
  · exact sampledCliffordScore_le S κ L bits first second ψ hMass (η μ) hCHSH decode
  · intro axes
    by_cases hOut : 9 ≤ second.outW.length
    · let wire := second.outW.get ⟨0, by omega⟩
      have hFailure := sourceExtractedPreparation_failure_of_score S κ L bits first second prep decode ε (η μ) hε
        (hη μ).le hCHSH hScore hDifference hCombination wire hOut anchor axes
      change sourceAttemptFailure S κ L first second ψ decode anchor axes ≤ _ at hFailure
      exact hFailure.trans (canonicalPreparationLoss_le bits ε (η μ) hε (hη μ).le)
    · have hDeficit := sourceShortReadout_deficit S κ L bits first second ψ hMass decode ε (η μ)
        (hη μ).le hScore (Nat.lt_of_not_ge hOut)
      have hBound := sourceAttemptFailure_le_mass S κ L first second ψ decode anchor axes
      rw [hMass] at hBound
      exact hBound.trans hDeficit

/-- Choose one eventual security parameter for the encrypted source attempt. -/
theorem sourceAttempt_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧ SourceAttemptAtPower S b η := by
  obtain ⟨b, η, hb, hη, hSecure⟩ := hS.powerSecurityWithLoss
  exact ⟨b, η, hb, hη, sourceAttempt_of_powerSecurity hS.1 hη hSecure⟩

end QSampVerif.HNTest
