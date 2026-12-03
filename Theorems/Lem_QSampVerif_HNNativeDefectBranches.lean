import Theorems.Lem_QSampVerif_HNNativeDefectFamilies
import Theorems.Lem_QSampVerif_HNNativePhysicalFailure

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

/-- Each side in the bilinear expansion is the corresponding measured
branch of the complete binary G/B circuit, with its marker cleared. -/
theorem nativeDefectSide_physical {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (good : Bool) :
    let lab := oldSourceLabel S κ L first axes decode r
    let ψ := retainedSourceRecord S κ L first B prep anchor axes decode false r
    let C := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
    (fun p => let x := (retainedLayoutBasis n).symm p
      if x (retainedDefectWire n) then 0
      else runLayered C ψ (Function.update x (retainedDefectWire n) good)) =
      (fun p => nativeDefectSide S κ L first B prep anchor axes decode good r ((retainedLayoutBasis n).symm p)) := by
  let lab := oldSourceLabel S κ L first axes decode r
  let u := sourceSignedRecord S κ L first B prep anchor axes r
  let ψ := retainedSignedDataChart n u
  have hClean (x : Qubits (regularTagWidth n)) (j : Fin regularTagCount)
      (h : x (cleanWire (n + 1) regularTagCount j) = true) : ψ x = 0 :=
    retainedSignedDataChart_clean u x j h
  have hInput : retainedSourceRecord S κ L first B prep anchor axes decode false r = ψ := rfl
  have hRun := retainedDefectCircuit_projector axes (preparationBits lab) ψ hClean good
  dsimp only [lab] at hRun
  dsimp only
  rw [hInput, hRun]
  have hRaw : (fun p => ψ ((retainedLayoutBasis n).symm p)) = retainedLayoutState n u := rfl
  have hEval (z : MinusBasis 9 (Qubits n) → ℂ) :
      (fun p => retainedSignedDataChart n z ((retainedLayoutBasis n).symm p)) = retainedLayoutState n z := rfl
  have hGood : (fun p => retainedSourceRecord S κ L first B prep anchor axes decode true r
      ((retainedLayoutBasis n).symm p)) =
      sourceExtractionProjector axes (preparationBits (oldSourceLabel S κ L first axes decode r))
        (RetainedMemory n) *ᵥ retainedLayoutState n u := by
    simp only [retainedSourceRecord, if_true]
    rw [hEval]
    exact retainedLayoutState_projector axes (oldSourceLabel S κ L first axes decode r) u
  have hOld : (fun p => retainedSourceRecord S κ L first B prep anchor axes decode false r
      ((retainedLayoutBasis n).symm p)) = retainedLayoutState n u := rfl
  cases good
  · simp only [Bool.false_eq_true, if_false, Matrix.sub_mulVec, Matrix.one_mulVec, hRaw]
    rw [← hGood]
    change retainedLayoutState n u - _ = _
    rw [← hOld]
    rfl
  · simp only [if_true, hRaw, ← hGood]
    simp only [nativeDefectSide, if_true]

/-- Keeping both measured G/B outcomes preserves the original branch mass.
This also includes a bad or good outcome that is subsequently assigned abort. -/
theorem nativeDefectSide_total_mass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) :
    bornWeight (nativeDefectSide S κ L first B prep anchor axes decode false r) +
      bornWeight (nativeDefectSide S κ L first B prep anchor axes decode true r) =
      bornWeight (retainedSourceRecord S κ L first B prep anchor axes decode false r) := by
  let lab := oldSourceLabel S κ L first axes decode r
  let u := sourceSignedRecord S κ L first B prep anchor axes r
  let P := canonicalPreparationProjector (Qubits n) axes lab
  obtain ⟨hP, hP₂⟩ := canonicalPreparationProjector_projector (Qubits n) axes lab
  change Pᴴ = P at hP
  change P * P = P at hP₂
  have hQ : (1 - P)ᴴ = 1 - P := by simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  have hQ₂ : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP₂, sub_self, sub_zero]
  have hMass := bornWeight_control_projection_split (1 - P) P hQ hP hQ₂ hP₂ (sub_add_cancel 1 P) u
  calc
    _ = bornWeight (retainedSignedDataChart n ((1 - P) *ᵥ u)) +
        bornWeight (retainedSignedDataChart n (P *ᵥ u)) := by
      simp only [nativeDefectSide, retainedSourceRecord, if_true, Bool.false_eq_true, if_false,
        Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
      rfl
    _ = _ := by
      simp only [retainedSignedDataChart_bornWeight, retainedSourceRecord, Bool.false_eq_true, if_false]
      exact hMass

end QSampVerif.HNTest.NativeLabel
