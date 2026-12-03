import Theorems.Lem_QSampVerif_RSPMarkedPreparationRequest
import Theorems.Lem_QSampVerif_NativeRetainedDefectDispatch

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The measured basis is the original kept axes unless the selected
coherence family requests a forced coordinate. -/
def markedPreparationAxes (choice : Fin 21) (axes : Fin 9 → Axis) : Fin 9 → Axis :=
  Fin.cases axes (Fin.cases axes fun i : Fin 19 => forcedSourceAxes i axes) choice

theorem markedPreparationQuestion_paired (reference : Question 9) (axes : Fin 9 → Axis)
    (f : SourceDefectFamily) :
    markedPreparationQuestion reference (markedPreparationChoice (.paired f)) axes =
      preparationQuestion 9 (markedPreparationAxes (markedPreparationChoice (.paired f)) axes) := by
  rcases f with ⟨⟨i, sign⟩, pair⟩
  cases i <;> rfl

def markedDefectAxisIndex : Fin 9 × Fin 3 ≃ Fin 27 := finProdFinEquiv

/-- The axes are stored as consecutive three-bit codes, using the same
little-endian ordering as the runtime G/B comparison. -/
def markedDefectAxesCode (axes : Fin 9 → Axis) : Str :=
  List.ofFn fun j : Fin 27 =>
    let site := markedDefectAxisIndex.symm j
    (axes site.1).val.testBit site.2.val

theorem markedDefectAxesCode_read (axes : Fin 9 → Axis) (i : Fin 9) (j : Fin 3) :
    (markedDefectAxesCode axes).getD (markedDefectAxisIndex (i, j)).val false = (axes i).val.testBit j.val := by
  have hl : (markedDefectAxisIndex (i, j)).val < (markedDefectAxesCode axes).length := by
    simpa only [markedDefectAxesCode, List.length_ofFn] using (markedDefectAxisIndex (i, j)).isLt
  rw [List.getD_eq_getElem _ _ hl]
  simp only [markedDefectAxesCode, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

def markedDefectLabels (decoded : Str) : Qubits 9 := fun i => decoded.getD i.val false

def markedDefectLabelCode (decoded : Str) : Str := List.ofFn (markedDefectLabels decoded)

theorem markedDefectLabelCode_read (decoded : Str) (i : Fin 9) :
    (markedDefectLabelCode decoded).getD i.val false = markedDefectLabels decoded i := by
  have hi : i.val < (markedDefectLabelCode decoded).length := by
    simpa only [markedDefectLabelCode, List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  simp only [markedDefectLabelCode, List.getElem_ofFn, Fin.eta]

/-- Read the exact nine answer bits using the original short-reply
default, so malformed raw reports still determine a total native record. -/
theorem markedDefectLabelCode_polytime : PolyTimeComputable markedDefectLabelCode := by
  obtain ⟨read, hRead, hr⟩ := RSPTapeField.read_polytime
  let prependCount := encNat 0 ++ encNat 9
  have h : read ∘ (fun w => prependCount ++ w) = markedDefectLabelCode := by
    funext w
    change read (encNat 0 ++ (encNat 9 ++ w)) = _
    rw [hr]
    simp only [markedDefectLabelCode, Nat.zero_add]
    rfl
  rw [← h]
  exact hRead.comp (StringTransducers.prepend_polytime prependCount)

/-- The desired and forced axes are read from the original pair of mode
bits and tag coins selected for the same marked packet. -/
theorem rspMarkedDefectAxesCode_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (mode : RSPComputationMode) (equator : Fin 4) (choice : Fin 21) (bits : ℕ)
        (tags : Qubits (tagSampleBits bits)),
        let axes := rspPreparationAxes mode equator (sampleRSPTagAxes bits tags)
        f (tup [unary (markedModeIndex (mode, equator)).val, tup [unary choice.val, List.ofFn tags]]) =
          markedDefectAxesCode (markedPreparationAxes choice axes) := by
  choose code hCode hc using (fun (j : Fin 8) (choice : Fin 21) =>
    rspPreparationReadout_polytime (markedModeIndex.symm j).1 (markedModeIndex.symm j).2
      (fun axes => markedDefectAxesCode (markedPreparationAxes choice axes)))
  choose dispatch hDispatch hd using (fun j : Fin 8 => finiteProgramChoice_polytime (code j) (hCode j))
  obtain ⟨run, hRun, hr⟩ := finiteProgramChoice_polytime dispatch hDispatch
  refine ⟨run, hRun, ?_⟩
  intro mode equator choice bits tags
  rw [hr, hd, hc]
  simp only [Equiv.symm_apply_apply]

/-- The fresh prepared axes and clipped decoded label fill exactly the
literal readout predicates of the native coherent G/B circuit. -/
theorem NativeLabel.DefectRecordLayout.private_record {n m : ℕ} (D : NativeLabel.DefectRecordLayout n m)
    (x : Qubits m) (axes : Fin 9 → Axis) (label : Str)
    (hAxes : ∀ i j, x (D.record (.inr (.inl (i, j)))) =
      (markedDefectAxesCode axes).getD (markedDefectAxisIndex (i, j)).val false)
    (hLabel : ∀ i, x (D.record (.inr (.inr i))) = (markedDefectLabelCode label).getD i.val false) :
    ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (D.record (.inr i)) = NativeLabel.defectRecordBit (axes, markedDefectLabels label) (.inr i) := by
  rintro (⟨i, j⟩ | i)
  · exact (hAxes i j).trans (markedDefectAxesCode_read axes i j)
  · exact (hLabel i).trans (markedDefectLabelCode_read label i)

end QSampVerif.HNTest
