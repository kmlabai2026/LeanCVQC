import Theorems.Lem_QSampVerif_HNChshAxisComparison
import Theorems.Lem_QSampVerif_HNExactChshSign
import Theorems.Lem_QSampVerif_HNLinearRigidity

set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

/-- The exact coordinate sign at the CHSH coordinate is positive on the
source ensemble up to the measured rigid and CHSH deficits. -/
theorem sourceFirstCoordinateSign_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (j : Fin 9) :
    refMass (sourceQuestionDensity S κ L first prep q)
      (((signedCoordinateAxes (Qubits n) (0 : Fin 9)).axisSign - 1) *ₘ sourceSignedDilation B j) ≤
      18 * pureRigidityLoss bits ε η + 16 * sourceLocalLoss bits ε η + 44 * η +
        192 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
  let I := MinusBasis 9 (Qubits n)
  let V := sourceSignedDilation B j
  let ρ := sourceQuestionDensity S κ L first prep q
  let e := coordinateMask (0 : Fin 9)
  let M := signedCoordinateAxes (Qubits n) (0 : Fin 9)
  let W : Fin 3 → Axis := ![G, F, X]
  let N (i : Fin 3) := pauliBasisMatrix B (W i) e
  let T (i : Fin 3) : Matrix I I ℂ := minusSectorAction (pauliAxisWord (W i) e)
  let D := chshAxisComparison B
  let A := ∑ i, (chshAxisWeight i : ℂ) • T i
  let gap := 8 * sourceLocalLoss bits ε η + 22 * η + 96 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹)
  let loss := pureRigidityLoss bits ε η
  have hPure : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η := hHide.mono (by unfold mixedRigidityGateBudget; omega)
  have hTerm (i : Fin 3) : refMass ρ (V *ₘ N i - T i *ₘ V) ≤ loss :=
    sourcePureParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hPure hComb wire hOut q hFit j (W i) e
  have hEq : (∑ i, (chshAxisWeight i : ℂ) • N i) = D := chshAxisCombination_eq N
  have hRigidity := sourceDensity_linearCombination_rigidity_le S κ L first prep q chshAxisWeight N T V chshAxisWeight_abs_le
    (fun _ => loss) hTerm
  dsimp only at hRigidity
  rw [hEq] at hRigidity
  have hLoss : refMass ρ (V *ₘ D - A *ₘ V) ≤ 9 * loss := by
    change refMass ρ (V *ₘ D - A *ₘ V) ≤ _ at hRigidity
    refine hRigidity.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Fintype.card_fin, Finset.card_univ, Nat.cast_ofNat, nsmul_eq_mul]
    ring
  have hGap : refMass ρ (V *ₘ D) ≤ gap := by
    have h := chshAxisComparison_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore hHide hOut q hFit
    unfold ρ
    rw [sourceDensity_operator_left_isometry S κ L first prep q V D (sourceSignedDilation_isometry B j),
      sourceQuestionDensity_error]
    exact h
  have hA : A = T 2 *ₘ (M.axisSign - 1) := (chshAxisCombination_eq T).trans (signedCoordinate_chsh_gap (A := Qubits n) 0)
  have hComp : A *ₘ V = V *ₘ D - (V *ₘ D - A *ₘ V) := by abel
  have ht := sourceDensity_operator_sub_le S κ L first prep q (V *ₘ D) (V *ₘ D - A *ₘ V)
  dsimp only at ht
  rw [← hComp] at ht
  change refMass ρ (A *ₘ V) ≤ 2 * (refMass ρ (V *ₘ D) + refMass ρ (V *ₘ D - A *ₘ V)) at ht
  have hx : (T 2)ᴴ *ₘ T 2 = 1 := signedSectorAction_isometry (A := Qubits n) (pauliAxisWord (W 2) e)
  have hTarget : refMass ρ (A *ₘ V) = refMass ρ ((M.axisSign - 1) *ₘ V) := by
    have hAssoc : (T 2 *ₘ (M.axisSign - 1)) *ₘ V = T 2 *ₘ ((M.axisSign - 1) *ₘ V) :=
      Matrix.mul_assoc (T 2) (M.axisSign - 1) V
    rw [hA, hAssoc]
    exact sourceDensity_operator_left_isometry S κ L first prep q (T 2) ((M.axisSign - 1) *ₘ V) hx
  rw [hTarget] at ht
  change refMass ρ ((M.axisSign - 1) *ₘ V) ≤ _
  unfold gap at hGap
  linarith only [ht, hGap, hLoss]

end QSampVerif.HNTest
