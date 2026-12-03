import Theorems.Lem_QSampVerif_NativeSourceFilteredDefect
import Theorems.Lem_QSampVerif_NativeMarkedContinuation

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- Selecting a single new answer from the reconstructed chart is a
linear map on signed input operators. The copied answer is reset in the
retained register and remains available as a separate classical value. -/
noncomputable def markedAnswerRead {n : ℕ} (v : Qubits 9) :
    RetainedDensity n →ₗ[ℝ] Matrix (RetainedBasis n) (RetainedBasis n) ℂ where
  toFun := retainedAnswerBlock v
  map_add' X Y := by
    have h : retainedReportDensity v (X+Y) = retainedReportDensity v X + retainedReportDensity v Y := rfl
    simp only [retainedAnswerBlock,h,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    have h : retainedReportDensity v (c • X) = c • retainedReportDensity v X := rfl
    simp only [RingHom.id_apply,retainedAnswerBlock,h,Matrix.mul_smul,Matrix.smul_mul]

theorem markedAnswerRead_apply {n : ℕ} (v : Qubits 9) (ρ : RetainedDensity n) :
    markedAnswerRead v ρ = retainedAnswerBlock v ρ := rfl

/-- A fixed measured answer already pairs equal report bits on both
density axes. Independent dephasing of that same answer has no effect. -/
theorem markedAnswerRead_reconstructed {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : RetainedDensity n) :
    markedAnswerRead v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) =
      measureRetainedLabel n axes ρ v := by
  change retainedAnswerBlock v _ = retainedAnswerBlock v (classicalReconstruction axes ρ)
  have hRead :
      retainedReportDensity v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) =
        retainedReportDensity v (classicalReconstruction axes ρ) := by
    ext p q
    simp only [retainedReportDensity, Matrix.submatrix_apply, classicalReconstruction_apply]
    have he (z : Qubits (regularTagWidth n)) : Steane.replaceBits (retainedLabelLayout n).report z v ∘
        (retainedLabelLayout n).report = v := funext (Steane.replaceBits_inside _ _ _)
    simp only [he,if_true]
  unfold retainedAnswerBlock
  rw [hRead]

/-- The marked forced-family continuation physically twirls the exact
signed common-record operator and measures the requested new label.
The fixed-width tape gives the exact variable-length prefix average. -/
theorem nativeMarkedForced_read_average {n : ℕ} (axes : Fin 9 → Axis)
    (f : SourceDefectFamily) (i : Fin 19) (hi : f.1.1 = some i) (v : Qubits 9)
    (ρ : RetainedDensity n) :
    (1 / 2 : ℝ)^19 • (∑ w : Qubits 19,
      markedAnswerRead v (nativeWordChannel (nativeMarkedContinuationWord n (.paired f) axes w false) ρ)) =
      defectOuterMap n axes i f.1.2 ρ v := by
  rw [← map_sum (markedAnswerRead (n := n) v),← map_smul (markedAnswerRead (n := n) v),nativeMarkedContinuationWord_forced_average axes f i hi ρ]
  rw [markedAnswerRead_reconstructed]
  simp only [defectOuterMap,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  exact congrArg (fun X => measureRetainedLabel n axes X v) (nativeTwirlOuter_average n i f.1.2 ρ).symm

/-- For a label-only family, the outer native circuit either reads the
original label or reconstructs it using the original requested axes. -/
theorem nativeMarkedUnforced_read {n : ℕ} (axes : Fin 9 → Axis) (f : SourceDefectFamily)
    (hf : f.1.1 = none) (w : Qubits 19) (phase : Bool) (old v : Qubits 9)
    (ρ : RetainedDensity n) (hρ : RetainedCleanDensity ρ) :
    let c := nativeMarkedContinuationWord n (.paired f) axes w phase
    (if markedReconstructsLabel (.paired f) then markedAnswerRead v (nativeWordChannel c ρ)
      else if v = old then markedAnswerRead (fun _ => false) (nativeWordChannel c ρ) else 0) =
    (if f.1.2 then measureRetainedLabel n axes ρ v else if v = old then retainedLayoutMatrix ρ else 0) := by
  intro c
  have hWord : c = if f.1.2 then reconstructionCircuit (retainedLabelLayout n) axes else [] := by
    simp only [c,nativeMarkedContinuationWord,nativeMarkedMemoryWord,markedReconstructsLabel,hf,
      Option.elim_none,Option.isSome_none,Bool.false_or,List.nil_append]
  rw [hWord]
  simp only [markedReconstructsLabel,hf,Option.isSome_none,Bool.false_or]
  cases h : f.1.2
  · simp only [Bool.false_eq_true,if_false,nativeWordChannel_nil,LinearMap.id_apply]
    rw [markedAnswerRead_apply,retainedAnswerBlock_zero ρ hρ]
  · simp only [if_true]
    exact markedAnswerRead_reconstructed axes v ρ

/-- The physical ideal tape and reconstruction produce the same exact
labelled density on the measured quantum output. -/
theorem nativeMarkedIdeal_read_average {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : RetainedDensity n) :
    (1 / 2 : ℝ)^20 • (∑ w : Qubits 19 × Bool,
      markedAnswerRead v (nativeWordChannel (nativeMarkedContinuationWord n .ideal axes w.1 w.2) ρ)) =
      measureRetainedLabel n axes (nativeDephaseTwirl ρ) v := by
  rw [← map_sum (markedAnswerRead (n := n) v),← map_smul (markedAnswerRead (n := n) v),nativeMarkedContinuationWord_ideal_average]
  exact markedAnswerRead_reconstructed axes v _

end QSampVerif.HNTest.NativeLabel
