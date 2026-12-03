import Theorems.Lem_QSampVerif_HNNativeTwirlChannels

set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private theorem controlProjection_leftEigen {A : Type*} [Fintype A] [DecidableEq A]
    (T : Matrix A A ℂ) (hT : T * T = 1) (b : Bool) :
    T * controlProjection T b = answerSign b • controlProjection T b := by
  cases b <;> simp [controlProjection, answerSign, Matrix.mul_add, hT] <;> module

private theorem product_leftEigen {A J : Type*} [Fintype A] [DecidableEq A]
    (T : Matrix A A ℂ) (P : J → Matrix A A ℂ) (u : J) (z : ℂ)
    (hComm : ∀ j : J, Commute T (P j)) (hEigen : T * P u = z • P u)
    (l : List J) (hMem : u ∈ l) :
    T * projectorProduct P l = z • projectorProduct P l := by
  induction l with
  | nil => exact (List.not_mem_nil hMem).elim
  | cons j l ih =>
    simp only [projectorProduct]
    rcases List.mem_cons.mp hMem with rfl | hu
    · rw [← Matrix.mul_assoc, hEigen, Matrix.smul_mul]
    · rw [← Matrix.mul_assoc, (hComm j).eq, Matrix.mul_assoc, ih hu, Matrix.mul_smul]

/-- For a request fixed to the indicated Pauli, every good decoded branch
is an eigenstate of its exact signed source operator. -/
theorem sourceTwirl_goodProjector_eigen {A : Type*} [Fintype A] [DecidableEq A]
    (i : Fin 19) (axes : Fin 9 → Axis) (lab : Str)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1) :
    minusSectorAction (sourceTwirlTagElement i) * canonicalPreparationProjector A axes lab =
      answerSign (preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab) •
        canonicalPreparationProjector A axes lab := by
  let j := (sourceTwirlCoordinate i).2
  let U : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ := canonicalMixedParity axes (coordinateMask j)
  let P := preparationCoordinateEffect A axes lab
  have hWord : U = minusSectorAction (sourceTwirlTagElement i) := by
    unfold U
    rw [canonicalMixedParity_coordinate, hAxis, canonicalAxisParity_pauli _ _ (sourceTwirlAxis_isPauli i),
      sourceTwirlTagElement_eq_axis]
  rw [← hWord]
  unfold canonicalPreparationProjector
  apply product_leftEigen U P j _
  · intro k
    have h := canonicalMixedParity_coordinates_commute (A := A) axes j k
    have hU : U * canonicalMixedParity axes (coordinateMask k) =
        canonicalMixedParity axes (coordinateMask k) * U := h.eq
    change U * P k = P k * U
    simp only [P, preparationCoordinateEffect, controlProjection, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hU]
  · have h := canonicalMixedParity_coordinate_involution (A := A) axes j
    exact controlProjection_leftEigen U h.2 _
  · exact List.mem_ofFn.mpr ⟨j, rfl⟩

/-- The diagonal good dyad is fixed by the actual native word, including the
phase-corrected Y at the last coordinate of the source expansion. -/
theorem nativeTwirlGood_dyad_fixed {n : ℕ} (i : Fin 19) (axes : Fin 9 → Axis) (lab : Str)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    let v := retainedSignedDataChart n (canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ)
    nativeTwirlGenerator n i.val (Matrix.vecMulVec v (star v)) = Matrix.vecMulVec v (star v) := by
  let u := canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ
  let v := retainedSignedDataChart n u
  have hGen : nativeTwirlGenerator n i.val = nativeWordChannel (nativeSourceTwirlWord n i) := by
    change nativeWordChannel (if h : i.val < 19 then nativeSourceTwirlWord n ⟨i.val, h⟩ else []) = _
    rw [dif_pos i.isLt]
  have hAct := (retainedSignedDataChart_twirlWord i u).symm
  have hP := sourceTwirl_goodProjector_eigen (A := Qubits n) i axes lab hAxis
  have hV : runLayered (nativeSourceTwirlWord n i) v =
      answerSign (preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab) • v := by
    refine hAct.trans ?_
    rw [show (minusSectorAction (sourceTwirlTagElement i)) *ᵥ u =
        (minusSectorAction (sourceTwirlTagElement i) * canonicalPreparationProjector (Qubits n) axes lab) *ᵥ ψ
      from Matrix.mulVec_mulVec _ _ _, hP, Matrix.smul_mulVec, map_smul]
  change nativeTwirlGenerator n i.val (Matrix.vecMulVec v (star v)) = Matrix.vecMulVec v (star v)
  rw [hGen, nativeWordChannel_dyad, hV]
  cases preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab
  · simp [answerSign]
  · ext x y
    simp [answerSign, Matrix.vecMulVec_apply]

/-- The good output of the actual preparation request, with the old report
and its decoded label summed out after the exact branch projector. -/
noncomputable def physicalRetainedGoodDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
    let lab := decodedLabel S κ L ℓ r q decode
    let v := retainedSignedDataChart n
      (canonicalPreparationProjector (Qubits n) axes lab *ᵥ (sourceSignedDilation B anchor *ᵥ φ r))
    Matrix.vecMulVec v (star v)

/-- The Section 12 projected-branch invariance, evaluated on the literal
native output for any fixed request prescribed at the relevant site. -/
theorem physicalRetainedGoodDensity_twirlTerm_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (i : Fin 19)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1) :
    sourceTwirlTerm (nativeTwirlGenerator n) i.val
      (physicalRetainedGoodDensity S κ L first B prep anchor axes decode) = 0 := by
  let Γ := physicalRetainedGoodDensity S κ L first B prep anchor axes decode
  have hFixed : nativeTwirlGenerator n i.val Γ = Γ := by
    simp only [Γ, physicalRetainedGoodDensity, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact nativeTwirlGood_dyad_fixed i axes _ hAxis _
  change sourceTwirlTerm (nativeTwirlGenerator n) i.val Γ = _
  simp only [sourceTwirlTerm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    hFixed, sub_self, smul_zero]

end QSampVerif.HNTest
