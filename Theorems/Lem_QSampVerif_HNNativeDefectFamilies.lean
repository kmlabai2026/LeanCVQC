import Theorems.Lem_QSampVerif_HNNativeSourceDecomposition

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The paper's three ordered G/B pairs. The Boolean is true for a good
branch and false for a bad branch. -/
def sourceDefectPair (i : Fin 3) : Bool × Bool :=
  ![(true, false), (false, true), (false, false)] i

noncomputable def nativeDefectSide {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (r : SourceRecord S κ L first) : QState (regularTagWidth n) :=
  let u := retainedSourceRecord S κ L first B prep anchor axes decode false r
  let g := retainedSourceRecord S κ L first B prep anchor axes decode true r
  if good then g else u - g

/-- A single coherence term before its outer native channel, retaining the
old decoded answer as its classical label. -/
noncomputable def nativeLabelledDefectPair {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (pair : Fin 3) : RetainedLabelBlocks n :=
  fun v => ∑ r : SourceRecord S κ L first,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      let left := nativeDefectSide S κ L first B prep anchor axes decode (sourceDefectPair pair).1 r
      let right := nativeDefectSide S κ L first B prep anchor axes decode (sourceDefectPair pair).2 r
      retainedLayoutMatrix (Matrix.vecMulVec left (star right))
    else 0

private theorem vecMulVec_real_sub_good {A : Type*} (u g : A → ℂ) :
    Matrix.vecMulVec u (star u) - Matrix.vecMulVec g (star g) =
      Matrix.vecMulVec g (star (u - g)) + Matrix.vecMulVec (u - g) (star g) +
        Matrix.vecMulVec (u - g) (star (u - g)) := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.sub_apply, star_sub]
  ring

theorem nativeLabelledSource_sub_good {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) :
    nativeLabelledSource S κ L first B prep anchor axes decode false -
        nativeLabelledSource S κ L first B prep anchor axes decode true =
      ∑ pair : Fin 3, nativeLabelledDefectPair S κ L first B prep anchor axes decode pair := by
  funext label
  simp only [Pi.sub_apply, Fin.sum_univ_three, Pi.add_apply, nativeLabelledSource, nativeLabelledDefectPair,
    sourceDefectPair, nativeDefectSide, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : label = preparationBits (oldSourceLabel S κ L first axes decode r)
  · simp only [h, if_true]
    let u := retainedSourceRecord S κ L first B prep anchor axes decode false r
    let g := retainedSourceRecord S κ L first B prep anchor axes decode true r
    exact congrArg retainedLayoutMatrix (vecMulVec_real_sub_good u g)
  · simp [h]

noncomputable def forcedDefectPairDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19)
    (decode : RSPFirstDecoder) (pair : Fin 3) : RetainedDensity n :=
  sourceAxisMean fun axes =>
    forgetRetainedLabel n (nativeLabelledDefectPair S κ L first B prep anchor (forcedSourceAxes i axes) decode pair)

theorem forcedSource_sub_good {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19)
    (decode : RSPFirstDecoder) :
    physicalRetainedForcedDensity S κ L first B prep anchor i -
        physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode =
      ∑ pair : Fin 3, forcedDefectPairDensity S κ L first B prep anchor i decode pair := by
  unfold physicalRetainedForcedDensity physicalRetainedForcedGoodDensity forcedDefectPairDensity sourceAxisMean
  rw [← smul_sub, ← Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have h := congrArg (forgetRetainedLabel n) (nativeLabelledSource_sub_good S κ L first B prep anchor
    (forcedSourceAxes i a) decode)
  simp only [map_sub, map_sum, forget_nativeLabelledSource, Bool.false_eq_true, if_false, if_true] at h
  exact h

/-- Average the native twirl continuation and reconstruct the requested output label. -/
noncomputable def defectOuterMap (n : ℕ) (axes : Fin 9 → Axis) (i : Fin 19) (b : Bool) :
    RetainedDensity n →ₗ[ℝ] RetainedLabelBlocks n :=
  (measureRetainedLabel n axes).comp (((1 / 2 : ℝ)^i.val) •
    ∑ coins : Qubits i.val, nativeWordChannel (nativeTwirlOuterWord n i b coins))

/-- The literal 120-term family uses old labels, reconstructed labels, or
the appropriate native twirl prefix on a forced-axis request. -/
noncomputable def nativeSourceDefectFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (f : SourceDefectFamily) : RetainedLabelBlocks n :=
  match f.1.1 with
  | none =>
    let pair := nativeLabelledDefectPair S κ L first B prep anchor axes decode f.2
    if f.1.2 then measureRetainedLabel n axes (forgetRetainedLabel n pair) else pair
  | some i =>
    defectOuterMap n axes i f.1.2 (forcedDefectPairDensity S κ L first B prep anchor i decode f.2)

private theorem sum_nativeSourceDefectFamilies {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) :
    let R := nativeLabelledSource S κ L first B prep anchor axes decode false
    let G := nativeLabelledSource S κ L first B prep anchor axes decode true
    let F := forgetRetainedLabel n
    let J := measureRetainedLabel n axes
    let diff (i : Fin 19) := physicalRetainedForcedDensity S κ L first B prep anchor i -
      physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode
    (∑ f : SourceDefectFamily, sourceDefectCoefficient f • nativeSourceDefectFamily S κ L first B prep anchor axes decode f) =
      ((R - G) - J (F (R - G))) + J (∑ i : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) i.val (diff i)) := by
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_option]
  congr 1
  · rw [Fintype.sum_bool]
    simp only [sourceDefectCoefficient, Option.isSome_none, Bool.false_eq_true, if_true, if_false,
      mul_one, neg_one_smul, one_smul, nativeSourceDefectFamily]
    let A (p : Fin 3) := nativeLabelledDefectPair S κ L first B prep anchor axes decode p
    let F := forgetRetainedLabel n
    let J := measureRetainedLabel n axes
    have hA : (∑ p, A p) = _ := (nativeLabelledSource_sub_good S κ L first B prep anchor axes decode).symm
    calc
      _ = -J (F (∑ p, A p)) + ∑ p, A p := by simp only [map_sum, Finset.sum_neg_distrib]; rfl
      _ = _ := by rw [hA]; abel
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [sourceDefectCoefficient, Option.isSome_some, Bool.false_eq_true, if_true, if_false,
      neg_one_mul, one_mul, nativeSourceDefectFamily]
    let V (p : Fin 3) := forcedDefectPairDensity S κ L first B prep anchor i decode p
    let C (b : Bool) := defectOuterMap n axes i b
    let D := physicalRetainedForcedDensity S κ L first B prep anchor i -
      physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode
    let J := measureRetainedLabel n axes
    let E (b : Bool) := ((1 / 2 : ℝ)^i.val) •
      ∑ coins : Qubits i.val, nativeWordChannel (nativeTwirlOuterWord n i b coins) D
    have hV : (∑ p, V p) = D := (forcedSource_sub_good S κ L first B prep anchor i decode).symm
    have hC (b : Bool) : C b D = J (E b) := by
      simp only [C, defectOuterMap, J, E, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    calc
      _ = (-(1 / 2 : ℝ)) • C true (∑ p, V p) + (1 / 2 : ℝ) • C false (∑ p, V p) := by
        simp only [map_sum, Finset.smul_sum]; rfl
      _ = (-(1 / 2 : ℝ)) • C true D + (1 / 2 : ℝ) • C false D := by rw [hV]
      _ = (1 / 2 : ℝ) • (C false D - C true D) := by module
      _ = J ((1 / 2 : ℝ) • (E false - E true)) := by
        rw [J.map_smul, J.map_sub (E false) (E true), ← hC false, ← hC true]
      _ = _ := (congrArg J (nativeSourceTwirlTerm_eq n i D)).symm

/-- Section 12's literal finite expansion. The remainder is the outcome-forgotten
CPA comparison, and all 120 families have exactly their paper coefficients. -/
theorem nativeSourceDefect_120 {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (reference : Question 9) :
    let R := nativeLabelledSource S κ L first B prep anchor axes decode false
    let refDensity := physicalRetainedSourceDensity S κ L first B prep anchor reference
    let requestedDensity := physicalRetainedSourceDensity S κ L first B prep anchor (preparationQuestion 9 axes)
    let alternate (i : Fin 19) := physicalRetainedForcedDensity S κ L first B prep anchor i
    let J := measureRetainedLabel n axes
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    R - J (nativeDephaseTwirl refDensity) =
      (∑ f : SourceDefectFamily, sourceDefectCoefficient f •
        nativeSourceDefectFamily S κ L first B prep anchor axes decode f) +
      J ((requestedDensity - refDensity) + ∑ i, T i (refDensity - alternate i)) := by
  dsimp only
  rw [sum_nativeSourceDefectFamilies]
  exact nativeSourceDefect_decomposition S κ L first B prep anchor axes decode reference

end QSampVerif.HNTest.NativeLabel
