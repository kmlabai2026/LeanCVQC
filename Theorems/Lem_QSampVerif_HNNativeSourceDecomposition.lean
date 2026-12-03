import Theorems.Lem_QSampVerif_HNNativeGoodReconstruction
import Theorems.Lem_QSampVerif_HNNativeTwirlDistribution
import Theorems.Lem_QSampVerif_HNNativeTwirlFinish

set_option autoImplicit false
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev RetainedDensity (n : ℕ) := Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ

abbrev RetainedLabelBlocks (n : ℕ) := Qubits 9 →
  Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ

/-- Sum the classical answer and undo the bookkeeping change of matrix basis. -/
noncomputable def forgetRetainedLabel (n : ℕ) : RetainedLabelBlocks n →ₗ[ℝ] RetainedDensity n where
  toFun X := (∑ v, X v).submatrix (retainedLayoutBasis n) (retainedLayoutBasis n)
  map_add' X Y := by
    ext a b
    simp [Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp [← Finset.smul_sum]

private theorem classicalReconstruction_as_average {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : RetainedDensity n) :
    classicalReconstruction axes ρ =
      ((1 / 2 : ℝ)^9) • ∑ r : Qubits 9, nativeWordChannel (reportPhaseWord (retainedLabelLayout n).report r)
        (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) :=
  (reportPhaseWord_average _ _).symm

/-- The native reconstruction with the answer dephased and separated from
the retained memory. Its exact outcome blocks have the same indexing as the old answer. -/
noncomputable def measureRetainedLabel (n : ℕ) (axes : Fin 9 → Axis) :
    RetainedDensity n →ₗ[ℝ] RetainedLabelBlocks n where
  toFun X v := retainedAnswerBlock v (classicalReconstruction axes X)
  map_add' X Y := by
    funext v
    have h : classicalReconstruction axes (X + Y) =
        classicalReconstruction axes X + classicalReconstruction axes Y := by
      simp only [classicalReconstruction_as_average, map_add, Finset.sum_add_distrib, smul_add]
    have hSlice (A B : RetainedDensity n) : retainedReportDensity v (A + B) =
        retainedReportDensity v A + retainedReportDensity v B := rfl
    simp only [Pi.add_apply, h, retainedAnswerBlock, hSlice, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    funext v
    have h : classicalReconstruction axes (c • X) = c • classicalReconstruction axes X := by
      simp only [classicalReconstruction_as_average, map_smul, ← Finset.smul_sum, smul_comm c]
    have hSlice (A : RetainedDensity n) : retainedReportDensity v (c • A) = c • retainedReportDensity v A := rfl
    simp only [RingHom.id_apply, Pi.smul_apply, h, retainedAnswerBlock, hSlice, Matrix.mul_smul, Matrix.smul_mul]

abbrev SourceRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) :=
  CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length

def oldSourceLabel {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) : Str :=
  decodedLabel S κ L (Question.frameWidth 9) r ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) decode

noncomputable def sourceSignedRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (r : SourceRecord S κ L first) : MinusBasis 9 (Qubits n) → ℂ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  sourceSignedDilation B anchor *ᵥ compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n)) r

/-- Real and good components of the same decoded branch. All private
encryption coins and raw quantum reports remain part of the branch index. -/
noncomputable def retainedSourceRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (r : SourceRecord S κ L first) :
    QState (regularTagWidth n) :=
  let u := sourceSignedRecord S κ L first B prep anchor axes r
  retainedSignedDataChart n (if good then
    canonicalPreparationProjector (Qubits n) axes (oldSourceLabel S κ L first axes decode r) *ᵥ u else u)

noncomputable def nativeLabelledSource {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) : RetainedLabelBlocks n :=
  fun v => ∑ r : SourceRecord S κ L first,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      let ψ := retainedSourceRecord S κ L first B prep anchor axes decode good r
      retainedLayoutMatrix (Matrix.vecMulVec ψ (star ψ))
    else 0

theorem forget_nativeLabelledSource {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) :
    forgetRetainedLabel n (nativeLabelledSource S κ L first B prep anchor axes decode good) =
      if good then physicalRetainedGoodDensity S κ L first B prep anchor axes decode
      else physicalRetainedSourceDensity S κ L first B prep anchor (preparationQuestion 9 axes) := by
  classical
  ext x y
  change ((∑ v, nativeLabelledSource S κ L first B prep anchor axes decode good v) _ _) = _
  simp only [nativeLabelledSource, Matrix.sum_apply]
  rw [Finset.sum_comm]
  have hOne (r : SourceRecord S κ L first) :
      (∑ v : Qubits 9, (if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
          retainedLayoutMatrix (Matrix.vecMulVec
            (retainedSourceRecord S κ L first B prep anchor axes decode good r)
            (star (retainedSourceRecord S κ L first B prep anchor axes decode good r))) else 0)
          (retainedLayoutBasis n x) (retainedLayoutBasis n y)) =
        Matrix.vecMulVec
          (retainedSourceRecord S κ L first B prep anchor axes decode good r)
          (star (retainedSourceRecord S κ L first B prep anchor axes decode good r)) x y := by
    let ψ := retainedSourceRecord S κ L first B prep anchor axes decode good r
    let ρ := Matrix.vecMulVec ψ (star ψ)
    let label := preparationBits (oldSourceLabel S κ L first axes decode r)
    have he (v : Qubits 9) : (if v = label then retainedLayoutMatrix ρ else 0)
        (retainedLayoutBasis n x) (retainedLayoutBasis n y) = (if v = label then ρ x y else 0) := by
      by_cases h : v = label <;> simp [h, retainedLayoutMatrix]
    change (∑ v : Qubits 9, (if v = label then retainedLayoutMatrix ρ else 0)
        (retainedLayoutBasis n x) (retainedLayoutBasis n y)) = ρ x y
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hOne]
  cases good <;>
    simp only [retainedSourceRecord, sourceSignedRecord, oldSourceLabel, physicalRetainedGoodDensity,
      physicalRetainedSourceDensity, Matrix.sum_apply, if_true, Bool.false_eq_true, if_false]

theorem measureRetainedLabel_ideal_branch {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : RetainedDensity n) (hρ : RetainedCleanDensity ρ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    measureRetainedLabel n axes (nativeDephaseTwirl ρ) v =
      P * dephaseDepolarizedSource (retainedLayoutMatrix ρ) * P := by
  change retainedAnswerBlock v (classicalReconstruction axes (nativeDephaseTwirl ρ)) = _
  rw [classicalReconstruction_branch axes v _ (nativeDephaseTwirl_clean ρ hρ)]
  exact congrArg (fun M => sourceExtractionProjector axes v (RetainedMemory n) * M *
    sourceExtractionProjector axes v (RetainedMemory n)) (nativeDephaseTwirl_eq_ideal ρ)

/-- The source defect is exactly the preparation projection defect and the
outcome-forgotten hiding residual, on the physical labelled source. -/
theorem nativeSourceDefect_decomposition {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (reference : Question 9) :
    let R := nativeLabelledSource S κ L first B prep anchor axes decode false
    let G := nativeLabelledSource S κ L first B prep anchor axes decode true
    let refDensity := physicalRetainedSourceDensity S κ L first B prep anchor reference
    let requestedDensity := physicalRetainedSourceDensity S κ L first B prep anchor (preparationQuestion 9 axes)
    let alternate (i : Fin 19) := physicalRetainedForcedDensity S κ L first B prep anchor i
    let projected (i : Fin 19) := physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode
    let J := measureRetainedLabel n axes
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    R - J (nativeDephaseTwirl refDensity) =
      ((R - G) - J (forgetRetainedLabel n (R - G)) + J (∑ i, T i (alternate i - projected i))) +
      J ((requestedDensity - refDensity) + ∑ i, T i (refDensity - alternate i)) := by
  dsimp only
  have hGood : measureRetainedLabel n axes (forgetRetainedLabel n
      (nativeLabelledSource S κ L first B prep anchor axes decode true)) =
        nativeLabelledSource S κ L first B prep anchor axes decode true := by
    rw [forget_nativeLabelledSource, if_pos rfl]
    funext v
    change retainedAnswerBlock v (classicalReconstruction axes
      (physicalRetainedGoodDensity S κ L first B prep anchor axes decode)) = _
    simpa only [nativeLabelledSource, retainedSourceRecord, sourceSignedRecord, oldSourceLabel, if_true] using
      physicalRetainedGoodDensity_reconstructed S κ L first B prep anchor axes decode v
  have hReal := forget_nativeLabelledSource S κ L first B prep anchor axes decode false
  simp only [if_false, Bool.false_eq_true] at hReal
  have h := source_defect_decomposition_at (forgetRetainedLabel n) (measureRetainedLabel n axes)
    (fun i : Fin 19 => sourceTwirlTerm (nativeTwirlGenerator n) i.val)
    (nativeLabelledSource S κ L first B prep anchor axes decode false)
    (nativeLabelledSource S κ L first B prep anchor axes decode true)
    (physicalRetainedSourceDensity S κ L first B prep anchor reference) _
    (physicalRetainedForcedDensity S κ L first B prep anchor)
    (fun i => physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode) hGood
    (nativeSourceTwirl_telescopes (physicalRetainedSourceDensity S κ L first B prep anchor reference))
    (fun i => physicalRetainedForcedGoodDensity_twirlTerm_zero S κ L first B prep anchor i decode)
  rw [hReal] at h
  exact h

end QSampVerif.HNTest.NativeLabel
