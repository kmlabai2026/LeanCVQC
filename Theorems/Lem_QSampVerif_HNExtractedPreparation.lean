import Theorems.Lem_QSampVerif_HNExtractionChart
import Theorems.Lem_QSampVerif_HNJointPreparation

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private abbrev chartMemoryDecidableEq (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) :=
  inferInstanceAs (DecidableEq ((Fin k → ZMod 2) × A))

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) := chartMemoryDecidableEq k A

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartOutput k A) :=
  inferInstanceAs (DecidableEq (Qubits k × (Bool × (ChartWord k × A))))

private theorem controlProjection_intertwines {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (V : Matrix J I ℂ) (X : Matrix I I ℂ) (Y : Matrix J J ℂ) (h : V *ₘ X = Y *ₘ V) (b : Bool) :
    V *ₘ controlProjection X b = controlProjection Y b *ₘ V := by
  change V * ((1 / 2 : ℂ) • (1 + answerSign b • X)) = ((1 / 2 : ℂ) • (1 + answerSign b • Y)) * V
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  exact congrArg (fun z => (1 / 2 : ℂ) • (V + answerSign b • z)) h

private theorem projectorProduct_intertwines {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (V : Matrix J I ℂ) (X : K → Matrix I I ℂ) (Y : K → Matrix J J ℂ) (h : ∀ i, V *ₘ X i = Y i *ₘ V)
    (l : List K) :
    V *ₘ projectorProduct X l = projectorProduct Y l *ₘ V := by
  induction l with
  | nil =>
    have hl : V *ₘ (1 : Matrix I I ℂ) = V := Matrix.mul_one V
    have hr : (1 : Matrix J J ℂ) *ₘ V = V := Matrix.one_mul V
    exact hl.trans hr.symm
  | cons i l ih =>
    change V *ₘ (X i *ₘ projectorProduct X l) = (Y i *ₘ projectorProduct Y l) *ₘ V
    have hL : V *ₘ (X i *ₘ projectorProduct X l) = (V *ₘ X i) *ₘ projectorProduct X l :=
      (Matrix.mul_assoc V (X i) (projectorProduct X l)).symm
    have hC : (Y i *ₘ V) *ₘ projectorProduct X l = Y i *ₘ (V *ₘ projectorProduct X l) :=
      Matrix.mul_assoc (Y i) V (projectorProduct X l)
    have hR : Y i *ₘ (projectorProduct Y l *ₘ V) = (Y i *ₘ projectorProduct Y l) *ₘ V :=
      (Matrix.mul_assoc (Y i) (projectorProduct Y l) V).symm
    rw [hL, h i, hC, ih, hR]

private theorem sourceSite_projector {k : ℕ} (w : Axis) (v b : Bool) (i : Fin k) :
    sourceSite i (if b then (sourceTagState (w, v)).map star else sourceTagState (w, v)) =
      controlProjection (sourceSite i (if b then (localCanonicalAxis w).map star else localCanonicalAxis w)) v := by
  have h₀ : sourceTagState (w, v) = controlProjection (localCanonicalAxis w) v :=
    sourceTagState_formula w v
  have h₁ : (controlProjection (localCanonicalAxis w) v).map star =
      controlProjection ((localCanonicalAxis w).map star) v := by
    have hTwo : star (2 : ℂ) = 2 := by simp [← Complex.ofReal_ofNat]
    ext x y
    cases x <;> cases y <;> cases v <;>
      norm_num [controlProjection, answerSign, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, hTwo, show (starRingEnd ℂ) 2 = 2 from hTwo] <;> ring
  have he (M : Matrix Bool Bool ℂ) : sourceSite i (controlProjection M v) = controlProjection (sourceSite i M) v := by
    simp only [controlProjection, sourceSite_smul, sourceSite_add, sourceSite_one]
  rw [h₀]
  cases b
  · exact he _
  · exact congrArg (sourceSite i) h₁ |>.trans (he _)

private theorem sourceAxisSite_projector {k : ℕ} (A : Type*) [DecidableEq A] (w : Axis) (v : Bool) (i : Fin k) :
    controlProjection (sourceAxisSite k A i w) v =
      sourceFlaggedOperator (ChartWord k × A) (fun b =>
        sourceSite i (if b then (sourceTagState (w, v)).map star else sourceTagState (w, v))) := by
  simp only [sourceSite_projector, controlProjection, sourceFlaggedOperator_smul, sourceFlaggedOperator_add,
    sourceFlaggedOperator_one, sourceAxisSite]

def preparationBits (lab : Str) : Qubits 9 := fun i => lab.getD i.val false

private theorem preparationReportedParity_coordinate (i : Fin 9) (lab : Str) :
    preparationReportedParity (coordinateMask i) lab = preparationBits lab i := by
  change dotBits (preparationBits lab) (coordinateMask i) = preparationBits lab i
  have h : dotBits (preparationBits lab) (coordinateMask i) = dotBits (coordinateMask i) (preparationBits lab) := by
    unfold dotBits
    exact Finset.sum_congr rfl fun j _ => Bool.and_comm _ _
  exact h.trans (dotBits_coordinate_left _ i)

/-- The abstract preparation projector becomes the paper's tensor product
of nine named one-site projectors, controlled by the conjugation flag. -/
theorem sourceCanonicalChart_preparation {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) :
    sourceCanonicalChart 9 A *ₘ canonicalPreparationProjector A axes lab =
      sourceExtractionProjector axes (preparationBits lab) (ChartWord 9 × MinusBasis 9 A) *ₘ
        sourceCanonicalChart 9 A := by
  let V := sourceCanonicalChart 9 A
  let X := preparationCoordinateEffect A axes lab
  let Y (i : Fin 9) := sourceFlaggedOperator (ChartWord 9 × MinusBasis 9 A) (fun b =>
    sourceSite i (if b then (sourceTagState (axes i, preparationBits lab i)).map star
      else sourceTagState (axes i, preparationBits lab i)))
  have hOne (i : Fin 9) : V *ₘ X i = Y i *ₘ V := by
    unfold X preparationCoordinateEffect Y
    rw [canonicalMixedParity_coordinate, preparationReportedParity_coordinate, ← sourceAxisSite_projector]
    have h := sourceCanonicalChart_coordinate (A := A) (axes i) i
    exact controlProjection_intertwines V _ _ h (preparationBits lab i)
  unfold canonicalPreparationProjector
  rw [sourceExtractionProjector_eq_flaggedSites]
  exact projectorProduct_intertwines V X Y hOne (List.ofFn id)

noncomputable def sourcePreparationIsometry {n : ℕ} (B : RoundStep n) (anchor : Fin 9) :
    Matrix (ChartOutput 9 (MinusBasis 9 (Qubits n))) (Qubits n) ℂ :=
  sourceCanonicalChart 9 (Qubits n) *ₘ sourceSignedDilation B anchor

private theorem compose_isometry {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    (A : Matrix K J ℂ) (B : Matrix J I ℂ) (hA : Aᴴ *ₘ A = 1) (hB : Bᴴ *ₘ B = 1) :
    (A *ₘ B)ᴴ *ₘ (A *ₘ B) = 1 := by
  change (A * B)ᴴ * (A * B) = 1
  rw [Matrix.conjTranspose_mul]
  have h : (Bᴴ *ₘ Aᴴ) *ₘ (A *ₘ B) = Bᴴ *ₘ ((Aᴴ *ₘ A) *ₘ B) := by
    change (Bᴴ * Aᴴ) * (A * B) = Bᴴ * ((Aᴴ * A) * B)
    rw [Matrix.mul_assoc, Matrix.mul_assoc Aᴴ]
  change (Bᴴ *ₘ Aᴴ) *ₘ (A *ₘ B) = 1
  rw [h, hA]
  exact (congrArg (Bᴴ *ₘ ·) (Matrix.one_mul B)).trans hB

theorem sourcePreparationIsometry_isometry {n : ℕ} (B : RoundStep n) (anchor : Fin 9) :
    (sourcePreparationIsometry B anchor)ᴴ *ₘ sourcePreparationIsometry B anchor = 1 :=
  compose_isometry _ _ (sourceCanonicalChart_isometry 9 (Qubits n)) (sourceSignedDilation_isometry B anchor)

private theorem extraction_complement_intertwines {k : ℕ} {I M : Type*}
    [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M] (W : Fin k → Axis) (v : Qubits k)
    (E : Matrix (Qubits k × (Bool × M)) I ℂ) (X : Matrix I I ℂ)
    (h : E *ₘ X = sourceExtractionProjector W v M *ₘ E) :
    sourceExtractionComplement W v M *ₘ E = E *ₘ (1 - X) := by
  change (1 - sourceExtractionProjector W v M) * E = E * (1 - X)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  exact congrArg (E - ·) h.symm

/-- The preparation guarantee in the physical data chart. The probability
of failing the flag-controlled tensor-product projection is linear in the
test deficit on the entire ensemble of literal encrypted first reports. -/
theorem sourceExtractedPreparation_failure_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (anchor : Fin 9) (axes : Fin 9 → Axis) :
    let ℓ := Question.frameWidth 9
    let q := (preparationQuestion 9 axes).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let V := sourcePreparationIsometry B anchor
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
    (∑ r, sourceExtractionBranchFailure axes (preparationBits (label r))
      (ChartWord 9 × MinusBasis 9 (Qubits n)) (V *ᵥ φ r)) ≤ canonicalPreparationLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let E := sourceCanonicalChart 9 (Qubits n)
  let V := sourceSignedDilation B anchor
  let label (r : R) := decodedLabel S κ L ℓ r q decode
  let M := ChartWord 9 × MinusBasis 9 (Qubits n)
  let P (r : R) := sourceExtractionComplement axes (preparationBits (label r)) M
  let Q (r : R) := canonicalPreparationProjector (Qubits n) axes (label r)
  have he := sourceCanonicalChart_isometry 9 (Qubits n)
  have hOne (r : R) : sourceExtractionBranchFailure axes (preparationBits (label r)) M ((E *ₘ V) *ᵥ φ r) =
        bornWeight (((1 - Q r) *ₘ V) *ᵥ φ r) := by
    have h : sourceExtractionBranchFailure axes (preparationBits (label r)) M ((E *ₘ V) *ᵥ φ r) =
        bornWeight (P r *ᵥ ((E *ₘ V) *ᵥ φ r)) :=
      sourceExtractionBranchFailure_bornWeight axes (preparationBits (label r)) M ((E *ₘ V) *ᵥ φ r)
    rw [h, Matrix.mulVec_mulVec]
    have hEq : P r *ₘ E = E *ₘ (1 - Q r) :=
      extraction_complement_intertwines axes (preparationBits (label r)) E (Q r) (sourceCanonicalChart_preparation axes (label r))
    have hAssoc : P r *ₘ (E *ₘ V) = (P r *ₘ E) *ₘ V := (Matrix.mul_assoc _ _ _).symm
    have hAssoc' : (E *ₘ (1 - Q r)) *ₘ V = E *ₘ ((1 - Q r) *ₘ V) := Matrix.mul_assoc _ _ _
    change bornWeight ((P r *ₘ (E *ₘ V)) *ᵥ φ r) = bornWeight (((1 - Q r) *ₘ V) *ᵥ φ r)
    rw [hAssoc, hEq, hAssoc', ← Matrix.mulVec_mulVec, bornWeight_isometry E he]
  change (∑ r : R, sourceExtractionBranchFailure axes (preparationBits (label r)) M ((E *ₘ V) *ᵥ φ r)) ≤ _
  simp only [hOne]
  exact canonicalPreparation_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut anchor axes

end QSampVerif.HNTest
