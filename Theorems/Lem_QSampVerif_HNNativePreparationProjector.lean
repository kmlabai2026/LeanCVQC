import Theorems.Lem_QSampVerif_HNNativeLabelLayout

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePauliTag ExtendedPauli
open scoped Matrix

/-- Amplitudes of the concrete chart in its data, orientation and memory basis. -/
noncomputable def retainedLayoutState (n : ℕ) :
    (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (Qubits 9 × (Bool × RetainedMemory n) → ℂ) where
  toFun ψ p := retainedSignedDataChart n ψ ((retainedLayoutBasis n).symm p)
  map_add' ψ φ := by
    funext p
    rw [map_add]
    rfl
  map_smul' a ψ := by
    funext p
    rw [map_smul]
    rfl

private theorem retainedLayoutState_apply {n : ℕ} (ψ : MinusBasis 9 (Qubits n) → ℂ)
    (p : Qubits 9 × (Bool × RetainedMemory n)) :
    retainedLayoutState n ψ p = retainedSignedDataChart n ψ ((retainedLayoutBasis n).symm p) := rfl

private theorem retainedDataWire_eq (n : ℕ) (i : Fin 9) :
    retainedDataWire n i = retainedDataEmbedding n i := rfl

private noncomputable def localOrientation (w : Axis) (b : Bool) : Matrix Bool Bool ℂ :=
  if b then (localCanonicalAxis w).map star else localCanonicalAxis w

private noncomputable def liftAxis (M : Type*) [DecidableEq M] (i : Fin 9) (w : Axis) :
    Matrix (Qubits 9 × (Bool × M)) (Qubits 9 × (Bool × M)) ℂ :=
  sourceFlaggedOperator M (fun b => sourceSite i (localOrientation w b))

private noncomputable def equatorialScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem localOrientation_diagonalAxis (plus b : Bool) :
    localOrientation (if plus then G else F) b =
      equatorialScale • (localOrientation Y b + (if plus then 1 else (-1 : ℂ)) • localOrientation X b) := by
  have hX : localCanonicalAxis X = pauliX := rfl
  have hY : localCanonicalAxis Y = pauliY := rfl
  have hF : localCanonicalAxis F = sourceAxisF := rfl
  have hG : localCanonicalAxis G = sourceAxisG := rfl
  cases plus <;> cases b <;>
    ext x y <;>
    simp [localOrientation, hX, hY, hF, hG, sourceAxisF, sourceAxisG, equatorialScale, Complex.real_smul,
      sub_eq_add_neg] <;> ring

private theorem liftAxis_diagonalAxis (M : Type*) [DecidableEq M] (i : Fin 9) (plus : Bool) :
    liftAxis M i (if plus then G else F) =
      equatorialScale • (liftAxis M i Y + (if plus then 1 else (-1 : ℂ)) • liftAxis M i X) := by
  have h : (fun b => sourceSite i (localOrientation (if plus then G else F) b)) =
      fun b => equatorialScale • (sourceSite i (localOrientation Y b) +
        (if plus then 1 else (-1 : ℂ)) • sourceSite i (localOrientation X b)) := by
    funext b
    rw [localOrientation_diagonalAxis, sourceSite_smul, sourceSite_add, sourceSite_smul]
  simp only [liftAxis]
  rw [h, sourceFlaggedOperator_smul, sourceFlaggedOperator_add, sourceFlaggedOperator_smul]

private theorem canonicalParity_diagonalAxis {A : Type*} [Fintype A] [DecidableEq A] (i : Fin 9) (plus : Bool) :
    canonicalAxisParity (A := A) (if plus then G else F) (coordinateMask i) =
      equatorialScale • (canonicalAxisParity Y (coordinateMask i) +
        (if plus then 1 else (-1 : ℂ)) • canonicalAxisParity X (coordinateMask i)) := by
  let E := sourceCanonicalChart 9 A
  have hE : Eᴴ * E = 1 := sourceCanonicalChart_isometry 9 A
  let U (w : Axis) := canonicalAxisParity (A := A) w (coordinateMask i)
  have hU (w : Axis) : E * U w = liftAxis (ChartWord 9 × MinusBasis 9 A) i w * E :=
    sourceCanonicalChart_coordinate w i
  have h : E * U (if plus then G else F) =
      E * (equatorialScale • (U Y + (if plus then 1 else (-1 : ℂ)) • U X)) := by
    rw [hU, liftAxis_diagonalAxis]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hU]
  have hh := congrArg (fun M => Eᴴ * M) h
  simpa only [← Matrix.mul_assoc, hE, Matrix.one_mul] using hh

private theorem retainedLayoutState_X {n : ℕ} (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalAxisParity X (coordinateMask i) *ᵥ ψ) =
      liftAxis (RetainedMemory n) i X *ᵥ retainedLayoutState n ψ := by
  rw [canonicalAxisParity_pauli _ _ (by decide : X ≠ F ∧ X ≠ G),
    show pauliAxisWord X (coordinateMask i) = xWord (coordinateMask i) from rfl]
  funext ⟨q, b, m⟩
  simp only [retainedLayoutState_apply, retainedSignedDataChart_X, run_bitFlipWord, retainedDataWire_eq,
    liftAxis, sourceFlaggedOperator_mulVec, sourceSite_mulVec, bitFlip, flipAt,
    retainedLayoutBasis_symm_data, retainedBasis_updateData]
  cases b <;> cases q i <;>
    simp [localOrientation, localCanonicalAxis, X, pauliX]

private theorem retainedLayoutState_Z {n : ℕ} (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalAxisParity Z (coordinateMask i) *ᵥ ψ) =
      liftAxis (RetainedMemory n) i Z *ᵥ retainedLayoutState n ψ := by
  rw [canonicalAxisParity_pauli _ _ (by decide : Z ≠ F ∧ Z ≠ G),
    show pauliAxisWord Z (coordinateMask i) = zWord (coordinateMask i) from rfl]
  funext ⟨q, b, m⟩
  simp only [retainedLayoutState_apply, retainedSignedDataChart_Z, run_bitPhaseWord, retainedDataWire_eq,
    liftAxis, sourceFlaggedOperator_mulVec, sourceSite_mulVec, bitPhase, retainedLayoutBasis_symm_data]
  cases b <;> cases h : q i <;>
    simp [localOrientation, localCanonicalAxis, Z, pauliZ, answerSign]
  all_goals rw [← h, Function.update_eq_self]

private theorem minusY_product {n : ℕ} (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    minusSectorAction (yWord (coordinateMask i)) *ᵥ ψ =
      Complex.I • (sourceConjugationFlag *ᵥ (minusSectorAction (xWord (coordinateMask i)) *ᵥ
        (minusSectorAction (zWord (coordinateMask i)) *ᵥ ψ))) := by
  have h := congrArg (fun x : MinusBasis 9 (Qubits n) → ℂ => Complex.I • x)
    (sourceConjugationFlag_product (Qubits n) i ψ)
  rw [smul_smul, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_smul] at h
  exact h.symm

private theorem retainedLayoutState_Y {n : ℕ} (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalAxisParity Y (coordinateMask i) *ᵥ ψ) =
      liftAxis (RetainedMemory n) i Y *ᵥ retainedLayoutState n ψ := by
  rw [canonicalAxisParity_pauli _ _ (by decide : Y ≠ F ∧ Y ≠ G),
    show pauliAxisWord Y (coordinateMask i) = yWord (coordinateMask i) from rfl]
  funext ⟨q, b, m⟩
  rw [retainedLayoutState_apply, minusY_product, map_smul, retainedSignedDataChart_flag, retainedSignedDataChart_X,
    retainedSignedDataChart_Z,
    run_bitPhaseWord, run_bitFlipWord, run_bitPhaseWord]
  simp only [retainedLayoutState_apply, liftAxis, sourceFlaggedOperator_mulVec, sourceSite_mulVec,
    Pi.smul_apply, smul_eq_mul, retainedDataWire_eq, bitPhase, bitFlip, flipAt,
    retainedLayoutBasis_symm_flag, retainedLayoutBasis_symm_data, Function.update_self, retainedBasis_updateData]
  cases b <;> cases h : q i <;>
    simp [localOrientation, localCanonicalAxis, Y, pauliY, answerSign, h] <;> ring

private theorem retainedLayoutState_axis {n : ℕ} (w : Axis) (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalAxisParity w (coordinateMask i) *ᵥ ψ) =
      liftAxis (RetainedMemory n) i w *ᵥ retainedLayoutState n ψ := by
  have hW : w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G :=
    (by decide : ∀ w : Axis, w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G) w
  have hExtra (plus : Bool) :
      retainedLayoutState n (canonicalAxisParity (if plus then G else F) (coordinateMask i) *ᵥ ψ) =
      liftAxis (RetainedMemory n) i (if plus then G else F) *ᵥ retainedLayoutState n ψ := by
    rw [canonicalParity_diagonalAxis, liftAxis_diagonalAxis]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, map_smul, map_add, retainedLayoutState_X, retainedLayoutState_Y]
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · exact retainedLayoutState_X i ψ
  · exact retainedLayoutState_Y i ψ
  · exact retainedLayoutState_Z i ψ
  · exact hExtra false
  · exact hExtra true

private theorem liftSiteEffect (M : Type*) [DecidableEq M] (i : Fin 9) (w : Axis) (v : Bool) :
    sourceFlaggedOperator M (fun b => sourceSite i (siteEffect w b v)) =
      controlProjection (liftAxis M i w) v := by
  have hState : sourceTagState (w, v) = controlProjection (localCanonicalAxis w) v :=
    sourceTagState_formula w v
  have hConj : (controlProjection (localCanonicalAxis w) v).map star =
      controlProjection ((localCanonicalAxis w).map star) v := by
    have hTwo : star (2 : ℂ) = 2 := by simp [← Complex.ofReal_ofNat]
    ext x y
    cases x <;> cases y <;> cases v <;>
      norm_num [controlProjection, answerSign, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, hTwo, show (starRingEnd ℂ) 2 = 2 from hTwo] <;> ring
  have hEffect (b : Bool) : siteEffect w b v = controlProjection (localOrientation w b) v := by
    cases b
    · exact hState
    · exact (congrArg (fun U : Matrix Bool Bool ℂ => U.map star) hState).trans hConj
  simp only [hEffect, liftAxis, controlProjection, sourceSite_smul, sourceSite_add, sourceSite_one,
    sourceFlaggedOperator_smul, sourceFlaggedOperator_add, sourceFlaggedOperator_one]

private theorem preparationBit_coordinate (i : Fin 9) (lab : Str) :
    preparationReportedParity (coordinateMask i) lab = preparationBits lab i := by
  change dotBits (preparationBits lab) (coordinateMask i) = preparationBits lab i
  have h : dotBits (preparationBits lab) (coordinateMask i) = dotBits (coordinateMask i) (preparationBits lab) := by
    unfold dotBits
    exact Finset.sum_congr rfl fun j _ => Bool.and_comm _ _
  exact h.trans (dotBits_coordinate_left _ i)

/-- The literal physical source extraction intertwines the exact canonical
preparation projector for every one of the five basis choices at every site. -/
theorem retainedLayoutState_projector {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ) =
      sourceExtractionProjector axes (preparationBits lab) (RetainedMemory n) *ᵥ
        retainedLayoutState n ψ := by
  let K := retainedLayoutState n
  let p (i : Fin 9) := preparationCoordinateEffect (Qubits n) axes lab i
  let q (i : Fin 9) := sourceFlaggedOperator (RetainedMemory n)
    (fun b => sourceSite i (siteEffect (axes i) b (preparationBits lab i)))
  have hSite (i : Fin 9) (u : MinusBasis 9 (Qubits n) → ℂ) : K (p i *ᵥ u) = q i *ᵥ K u := by
    unfold p q preparationCoordinateEffect
    rw [canonicalMixedParity_coordinate, preparationBit_coordinate, liftSiteEffect]
    simp only [controlProjection, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      map_smul, map_add, K, retainedLayoutState_axis]
  rw [sourceExtractionProjector_eq_flaggedSites]
  change K (projectorProduct p (List.finRange 9) *ᵥ ψ) =
    projectorProduct q (List.finRange 9) *ᵥ K ψ
  generalize List.finRange 9 = sites
  induction sites with
  | nil => simp [projectorProduct]
  | cons i sites ih =>
    simp only [projectorProduct, ← Matrix.mulVec_mulVec, hSite, ih]

end QSampVerif.HNTest.NativeLabel
