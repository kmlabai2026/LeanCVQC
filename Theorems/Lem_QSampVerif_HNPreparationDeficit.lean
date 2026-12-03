import Theorems.Lem_QSampVerif_HNJointPreparation

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- An absolute constant for the nine-qubit source. The intentionally
coarse bound keeps measurement rigidity and finite sampling in one scale. -/
noncomputable def canonicalPreparationConstant : ℝ :=
  10 ^ (31 : ℕ) * ((sourceCoinCount : ℝ) + 1)

theorem canonicalPreparationLoss_le (bits : ℕ) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    canonicalPreparationLoss bits ε η ≤
      canonicalPreparationConstant * (ε + ((2 : ℝ)^bits)⁻¹ + η) := by
  let δ := sourceLocalLoss bits ε η
  let e := ε + ((2 : ℝ)^bits)⁻¹
  let c : ℝ := sourceCoinCount
  let W := (c + 1) * (e + η)
  have he : 0 ≤ e := by unfold e; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hBoth : e + η ≤ W := by
    have h := mul_nonneg hc (add_nonneg he hη)
    unfold W
    linarith only [h]
  have hηW : η ≤ W := by linarith only [hBoth, he]
  have hSqrt : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg (2 : ℝ)]
  have hSqrt' : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg (2 : ℝ)]
  have hPhase : Real.sqrt 2 * e ≤ 2 * W := by
    exact (mul_le_mul_of_nonneg_right hSqrt' he).trans (mul_le_mul_of_nonneg_left (le_trans (by linarith) hBoth) (by norm_num))
  have hFrac : η / (4 * Real.sqrt 2) ≤ η := by
    apply (div_le_iff₀ (by positivity)).2
    have h : 1 ≤ 4 * Real.sqrt 2 := by linarith only [hSqrt]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hη
  have hδ : δ ≤ 6 * W := by
    change c * (6 * e + η / (4 * Real.sqrt 2)) ≤ 6 * W
    calc
      _ ≤ c * (6 * (e + η)) := mul_le_mul_of_nonneg_left (by linarith only [hFrac, hη]) hc
      _ ≤ (c + 1) * (6 * (e + η)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by unfold W; ring
  simp only [canonicalPreparationLoss, mixedRigidityLoss, parityWordLoss, mixedBasisDecompositionLoss,
    pureRigidityLoss, globalSignLoss, firstSignLoss, adjacentSignLoss, bellEdgeSignLoss, canonicalPreparationConstant]
  change _ ≤ 10 ^ (31 : ℕ) * (c + 1) * (e + η)
  have hExp : (10 : ℝ)^31 * (c + 1) * (e + η) = (10 : ℝ)^31 * W := by unfold W; ring
  rw [hExp]
  dsimp only [δ] at hδ
  dsimp only [e] at hPhase
  nlinarith only [hδ, hηW, hPhase, hW]

/-- The full source score cap and the canonical preparation failure bound
use the same actual encrypted experiment and security error. -/
theorem sourceScore_and_preparationDeficit {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) :
    let ω := (22 + Real.sqrt 2) / 24
    let ψ := runLayered prep (zeroState n)
    let w := sampledCliffordScore S κ L (bits + 120) first B ψ decode
    w ≤ ω + η / (24 * Real.sqrt 2) + ((2 : ℝ)^bits)⁻¹ ∧
    ∀ axes : Fin 9 → Axis,
      let ℓ := Question.frameWidth 9
      let q := (preparationQuestion 9 axes).fixedCode ℓ
      let φ := compiledCHSHFirstState S κ L ℓ first q ψ
      let V := sourceSignedDilation B j
      let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
      (∑ r, bornWeight (((1 - canonicalPreparationProjector (Qubits n) axes (label r)) *ₘ V) *ᵥ φ r)) ≤
        canonicalPreparationConstant * (max (ω - w) 0 + ((2 : ℝ)^bits)⁻¹ + η) := by
  let ω := (22 + Real.sqrt 2) / 24
  let ψ := runLayered prep (zeroState n)
  let w := sampledCliffordScore S κ L (bits + 120) first B ψ decode
  let ε := max (ω - w) 0
  have hε : 0 ≤ ε := le_max_right _ _
  have hScore : ω - ε ≤ w := by
    have h := le_max_left (ω - w) (0 : ℝ)
    change ω - w ≤ ε at h
    linarith only [h]
  have hNorm : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  constructor
  · exact sampledCliffordScore_le S κ L bits first B ψ hNorm η hChsh decode
  · intro axes
    exact (canonicalPreparation_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut j axes).trans (canonicalPreparationLoss_le bits ε η hε hη)

end QSampVerif.HNTest
