import Theorems.Lem_QSampVerif_HNNativeDefectOperators
import Theorems.Lem_QSampVerif_HNNativeTwirlProjection
import Theorems.Lem_QSampVerif_HNNativeGoodReconstruction

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli NativeFiniteChoice
open scoped Matrix

/-- Express the actual good retained operator in the original native
coordinates, keeping the complete first-response record fixed. -/
noncomputable def nativeSourceRawGoodOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) : Matrix (Qubits (regularTagWidth n)) (Qubits n) ℂ :=
  (nativeDefectSideOperator S κ L first next anchor axes decode true r).submatrix (retainedLayoutBasis n) id

/-- On any original incoming amplitude, the rectangular retained
operator is the actual native good projection for that same record. -/
theorem nativeSourceRawGoodOperator_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (input : QState n) :
    let lab := oldSourceLabel S κ L first axes decode r
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let u := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
    nativeSourceRawGoodOperator S κ L first next anchor axes decode r *ᵥ input =
      retainedSignedDataChart n (canonicalPreparationProjector (Qubits n) axes lab *ᵥ u) := by
  intro lab q u
  have hState :
      nativeDefectSideOperator S κ L first next anchor axes decode true r *ᵥ input =
        retainedLayoutState n (canonicalPreparationProjector (Qubits n) axes lab *ᵥ u) := by
    rw [nativeDefectSideOperator, ← Matrix.mulVec_mulVec, retainedRecordOperator_mulVec]
    simp only [if_true]
    exact (retainedLayoutState_projector axes lab u).symm
  funext x
  have h := congrFun hState (retainedLayoutBasis n x)
  change _ = retainedSignedDataChart n
    (canonicalPreparationProjector (Qubits n) axes lab *ᵥ u) ((retainedLayoutBasis n).symm (retainedLayoutBasis n x)) at h
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The actual forced-source twirl fixes the good branch for every
incoming operator, even after conditioning on one fixed original
ciphertext and raw reply. -/
theorem nativeSourceRawGood_twirlTerm_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (i : Fin 19) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1) :
    let G := nativeSourceRawGoodOperator S κ L first next anchor axes decode r
    sourceTwirlTerm (nativeTwirlGenerator n) i.val (G * ρ * Gᴴ) = 0 := by
  intro G
  let U := (nativeCircuitLinear (nativeSourceTwirlWord n i)).toMatrix'
  let lab := oldSourceLabel S κ L first axes decode r
  let c := answerSign (preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab)
  have hState (x : QState n) : runLayered (nativeSourceTwirlWord n i) (G *ᵥ x) = c • (G *ᵥ x) := by
    rw [nativeSourceRawGoodOperator_mulVec]
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let u := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q x r
    let v := canonicalPreparationProjector (Qubits n) axes lab *ᵥ u
    change runLayered (nativeSourceTwirlWord n i) (retainedSignedDataChart n v) = c • retainedSignedDataChart n v
    rw [← retainedSignedDataChart_twirlWord]
    unfold v
    rw [Matrix.mulVec_mulVec,sourceTwirl_goodProjector_eigen i axes lab hAxis,Matrix.smul_mulVec,map_smul]
  have hUG : U * G = c • G := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec]
    change (nativeCircuitLinear (nativeSourceTwirlWord n i)).toMatrix' *ᵥ (G *ᵥ x) = _
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',nativeCircuitLinear_apply,hState]
  have hc : c * star c = 1 := by
    unfold c
    cases preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab <;> simp [answerSign]
  have hFixed : nativeTwirlGenerator n i.val (G * ρ * Gᴴ) = G * ρ * Gᴴ := by
    have hWord : nativeTwirlGenerator n i.val = nativeWordChannel (nativeSourceTwirlWord n i) := by
      change nativeWordChannel (if h : i.val < 19 then nativeSourceTwirlWord n ⟨i.val,h⟩ else []) = _
      rw [dif_pos i.isLt]
    rw [hWord]
    change U * (G*ρ*Gᴴ) * Uᴴ = _
    rw [show U * (G*ρ*Gᴴ) * Uᴴ = (U*G)*ρ*(U*G)ᴴ by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc],hUG]
    simp only [Matrix.smul_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,smul_smul,mul_comm (star c) c,hc,one_smul]
  simp only [sourceTwirlTerm,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,hFixed,sub_self,smul_zero]

private theorem nativeSourceRawGood_zero_row {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (x : Qubits (regularTagWidth n)) (y : Qubits n)
    (j : Fin regularTagCount) (hx : x (cleanWire (n+1) regularTagCount j) = true) :
    nativeSourceRawGoodOperator S κ L first next anchor axes decode r x y = 0 := by
  have h := nativeSourceRawGoodOperator_mulVec S κ L first next anchor axes decode r (Pi.single y 1)
  dsimp only at h
  rw [Matrix.mulVec_single_one] at h
  change (nativeSourceRawGoodOperator S κ L first next anchor axes decode r).col y x = 0
  rw [h]
  exact retainedSignedDataChart_clean _ x j hx

/-- The exact native good density is clean on both axes of the original
register. This holds on arbitrary signed incoming operators. -/
theorem nativeSourceRawGood_clean {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let G := nativeSourceRawGoodOperator S κ L first next anchor axes decode r
    RetainedCleanDensity (G * ρ * Gᴴ) := by
  intro G x y j h
  rcases h with hx | hy
  · have hG (a : Qubits n) : G x a = 0 := nativeSourceRawGood_zero_row S κ L first next anchor axes decode r x a j hx
    simp only [Matrix.mul_apply,hG,zero_mul,Finset.sum_const_zero]
  · have hG (a : Qubits n) : G y a = 0 := nativeSourceRawGood_zero_row S κ L first next anchor axes decode r y a j hy
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,hG,star_zero,mul_zero,Finset.sum_const_zero]

/-- Reconstructing the native good source branch returns its exact
original private decoded label, even on arbitrary incoming operators
and before any public raw-report conditioning has been forgotten. -/
theorem nativeSourceRawGood_reconstructed {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) :
    let G := nativeSourceRawGoodOperator S κ L first next anchor axes decode r
    let M := nativeDefectSideOperator S κ L first next anchor axes decode true r
    let label := preparationBits (oldSourceLabel S κ L first axes decode r)
    measureRetainedLabel n axes (G * ρ * Gᴴ) v = if v = label then M * ρ * Mᴴ else 0 := by
  intro G M label
  change retainedAnswerBlock v (classicalReconstruction axes (G*ρ*Gᴴ)) = _
  rw [classicalReconstruction_branch axes v _ (nativeSourceRawGood_clean S κ L first next anchor axes decode r ρ)]
  have hDensity : retainedLayoutMatrix (G*ρ*Gᴴ) = M*ρ*Mᴴ := by
    let e := retainedLayoutBasis n
    change (G*ρ*Gᴴ).submatrix e.symm e.symm = _
    unfold G nativeSourceRawGoodOperator
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]
    have hM : (M.submatrix e id).submatrix e.symm id = M := by
      ext x y
      simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq]
    have hMt : (Mᴴ.submatrix id e).submatrix id e.symm = Mᴴ := by
      ext x y
      simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq]
    change (M.submatrix e id).submatrix e.symm id * ρ * (Mᴴ.submatrix id e).submatrix id e.symm = _
    rw [hM,hMt]
  rw [hDensity]
  let P := sourceExtractionProjector axes v (RetainedMemory n)
  have hP : Pᴴ = P := sourceExtractionProjector_hermitian axes v _
  have hM : P*M = if v = label then M else 0 := by
    have hM : M = sourceExtractionProjector axes label (RetainedMemory n) *
        retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r := rfl
    rw [hM,← Matrix.mul_assoc,show P = sourceExtractionProjector axes v (RetainedMemory n) from rfl,
      sourceProjector_orthogonal]
    by_cases hv : v = label <;> simp [hv]
  change P * (M*ρ*Mᴴ) * P = _
  rw [show P*(M*ρ*Mᴴ)*P = (P*M)*ρ*(P*M)ᴴ by
    rw [Matrix.conjTranspose_mul,hP]; simp only [Matrix.mul_assoc],hM]
  by_cases h : v = label <;> simp [h]


end QSampVerif.HNTest.NativeLabel
