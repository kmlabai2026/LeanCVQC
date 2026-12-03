import Theorems.Lem_QSampVerif_HNCanonicalCoordinates
import Theorems.Lem_QSampVerif_HNPreparationProjection

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

noncomputable def preparationCoordinateEffect (A : Type*) [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) (i : Fin 9) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  controlProjection (canonicalMixedParity axes (coordinateMask i)) (preparationReportedParity (coordinateMask i) lab)

noncomputable def canonicalPreparationProjector (A : Type*) [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  projectorProduct (preparationCoordinateEffect A axes lab) (List.ofFn id)

theorem preparationCoordinateEffect_projector (A : Type*) [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) (i : Fin 9) :
    (preparationCoordinateEffect A axes lab i)ᴴ = preparationCoordinateEffect A axes lab i ∧
      preparationCoordinateEffect A axes lab i * preparationCoordinateEffect A axes lab i =
        preparationCoordinateEffect A axes lab i := by
  have h := canonicalMixedParity_coordinate_involution (A := A) axes i
  exact controlProjection_projector _ h.1 h.2 _

theorem canonicalPreparationProjector_projector (A : Type*) [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) :
    (canonicalPreparationProjector A axes lab)ᴴ = canonicalPreparationProjector A axes lab ∧
      canonicalPreparationProjector A axes lab * canonicalPreparationProjector A axes lab =
        canonicalPreparationProjector A axes lab := by
  let P := preparationCoordinateEffect A axes lab
  have hElem (i : Fin 9) := preparationCoordinateEffect_projector A axes lab i
  have hComm (i j : Fin 9) : P i * P j = P j * P i := by
    have h := canonicalMixedParity_coordinates_commute (A := A) axes i j
    exact controlProjection_commutes _ _ h.eq _ _
  exact projectorProduct_projector P (fun i => (hElem i).1) (fun i => (hElem i).2) hComm (List.ofFn id)

noncomputable def canonicalPreparationLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  9 * (mixedRigidityLoss bits ε η + 1022 * globalSignLoss bits ε η + 2 * sourceLocalLoss bits ε η)

/-- The rejection mass of the full canonical preparation projector is
bounded on the literal encrypted preparation branch, including the label
decoded from each original first report. -/
theorem canonicalPreparation_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (axes : Fin 9 → Axis) :
    let ℓ := Question.frameWidth 9
    let q := (preparationQuestion 9 axes).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let V := sourceSignedDilation B j
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
    (∑ r, bornWeight (((1 - canonicalPreparationProjector (Qubits n) axes (label r)) *ₘ V) *ᵥ φ r)) ≤
      canonicalPreparationLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  let V := sourceSignedDilation B j
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let label (r : R) := decodedLabel S κ L ℓ r q decode
  let P (r : R) := preparationCoordinateEffect (Qubits n) axes (label r)
  let loss := mixedRigidityLoss bits ε η + 1022 * globalSignLoss bits ε η + 2 * sourceLocalLoss bits ε η
  let e (r : R) (i : Fin 9) := bornWeight (((1 - P r i) *ₘ V) *ᵥ φ r)
  let u (r : R) := bornWeight (((1 - canonicalPreparationProjector (Qubits n) axes (label r)) *ₘ V) *ᵥ φ r)
  have hLocal (r : R) : u r ≤ ∑ i, e r i := by
    have hProj (i : Fin 9) := preparationCoordinateEffect_projector (Qubits n) axes (label r) i
    exact projectorProduct_fin_missing_le_rect (P r) (fun i => (hProj i).1) (fun i => (hProj i).2) id V (φ r)
  have hCoordinate (i : Fin 9) : (∑ r, e r i) ≤ loss :=
    preparationParity_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut j axes (coordinateMask i)
  change (∑ r, u r) ≤ 9 * loss
  calc
    _ ≤ ∑ r, ∑ i, e r i := Finset.sum_le_sum fun r _ => hLocal r
    _ = ∑ i, ∑ r, e r i := Finset.sum_comm
    _ ≤ ∑ _ : Fin 9, loss := Finset.sum_le_sum fun i _ => hCoordinate i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

end QSampVerif.HNTest
