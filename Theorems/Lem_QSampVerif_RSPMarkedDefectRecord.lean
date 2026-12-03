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

private theorem markedModeIndex_val_for_record (mode : RSPComputationMode) (c : Fin 4) :
    (markedModeIndex (mode, c)).val = 4 * mode.codeBit.toNat + c.val := by
  cases mode
  · change c.val + 4 * 0 = 4 * 0 + c.val
    omega
  · change c.val + 4 * 1 = 4 * 1 + c.val
    omega

/-- The raw native response generates the complete private G/B record for
the same indexed request and retained mode. All test rounds keep the
separate inactive measurement control. -/
theorem rspMarkedIndexedDefectRecord_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (policy : SourceSubstitution SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        rspIndexedChoice C₀ modes.length d coins i = true →
        let A := rspIndexedRequest C₀ d modes coins i
        let retained := (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length
        let actual := rspPreparationAxes (modes.getD retained .computational) (bitsEquivFin 2 (coins i).equatorial)
          (sampleRSPTagAxes bits (coins i).tags)
        let measured := markedPreparationAxes (markedPreparationChoice policy) actual
        let label := rspMarkedFirstLabel (sourceFirstDecoder code) A reference policy (coins i) raw
        f (tup [rspMarkedIndexedInput C₀ d κ L bits i modes tape policy, code, raw]) =
          tup [markedDefectAxesCode measured, markedDefectLabelCode label] := by
  obtain ⟨decode, hDecode, hDec⟩ := rspMarkedIndexedFirstLabel_polytime hS reference
  obtain ⟨axis, hAxis, hAxisEq⟩ := rspMarkedDefectAxesCode_polytime
  obtain ⟨ordinal, hOrdinal, hOrd⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨coins, hCoins, hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨mode, hMode, hModeEq⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose outer hOuter hOut using (fun j : Fin 3 => tupField_polytime j)
  choose inner hInner hIn using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨tagField, hTagField, hTags⟩ := tupField_polytime (2 : Fin 6)
  let original := inner 0 ∘ outer 0
  let policy := inner 1 ∘ outer 0
  let rawTags := tagField ∘ coins ∘ inner 0 ∘ original
  let readMode := mode ∘ selfDelim ∘ ordinal ∘ original
  have hOriginal := (hInner 0).comp (hOuter 0)
  have hPolicy := (hInner 1).comp (hOuter 0)
  have hRawTags := hTagField.comp (hCoins.comp ((hInner 0).comp hOriginal))
  have hReadMode := hMode.comp (StringTransducers.selfDelim_polytime.comp (hOrdinal.comp hOriginal))
  let axisInput (w : Str) := tup [readMode w, tup [policy w, rawTags w]]
  have hAxisInput : PolyTimeComputable axisInput := hReadMode.tup2 (hPolicy.tup2 hRawTags)
  refine ⟨fun w => tup [axis (axisInput w), markedDefectLabelCode (decode w)],
    (hAxis.comp hAxisInput).tup2 (markedDefectLabelCode_polytime.comp hDecode), ?_⟩
  intro C₀ d κ L bits i modes tape code raw choice hC hd hK seed hKeep
  let A := rspIndexedRequest C₀ d modes seed i
  let mark := markedPreparationChoice choice
  let indexed := rspMarkedIndexedInput C₀ d κ L bits i modes tape choice
  let originalWord := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let row := tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i]
  let w := tup [indexed, code, raw]
  let retained := (rspKeptIndices (rspIndexedChoice C₀ modes.length d seed) modes.length i).length
  let m := modes.getD retained .computational
  let equator := bitsEquivFin 2 (seed i).equatorial
  have hOuterIn : outer 0 w = indexed := hOut 0 ![indexed, code, raw]
  have hOriginalIn : original w = originalWord := by
    change inner 0 (outer 0 w) = _
    rw [hOuterIn]
    exact hIn 0 ![originalWord, unary mark.val]
  have hChoice : policy w = unary mark.val := by
    change inner 1 (outer 0 w) = _
    rw [hOuterIn]
    exact hIn 1 ![originalWord, unary mark.val]
  have hRow : inner 0 originalWord = row := hIn 0 ![row, rspModeWord modes]
  have hRaw : rawTags w = List.ofFn (seed i).tags := by
    change tagField (coins (inner 0 (original w))) = _
    rw [hOriginalIn, hRow, hCoin C₀ modes.length d κ L bits i tape, RSPAttemptCoins.encode_fields]
    exact hTags (seed i).fields
  have hModeRead : readMode w = unary (markedModeIndex (m, equator)).val := by
    change mode (selfDelim (ordinal (original w))) = _
    rw [hOriginalIn, hOrd _ _ _ _ _ _ _ _ hC hd hK]
    let idx := (rspIndexedCodeIndex C₀ d modes seed i).val
    have hSingle : selfDelim (unary idx) = input (![idx] : Fin 1 → ℕ) := by simp [input, tup]
    change mode (selfDelim (unary idx)) = _
    rw [hSingle, hModeEq]
    change unary (idx - 1) = _
    have hIdx : idx = (markedModeIndex (m, equator)).val + 1 := by
      change (rspRequestCodeIndex (rspIndexedChoice C₀ modes.length d seed i) m equator).val = _
      rw [hKeep, rspRequestCodeIndex_value, markedModeIndex_val_for_record]
      simp
      omega
    rw [hIdx, Nat.add_sub_cancel]
  change tup [axis (axisInput w), markedDefectLabelCode (decode w)] = _
  rw [hDec C₀ d κ L bits i modes tape code raw choice hC hd hK]
  have hInput : axisInput w = tup [unary (markedModeIndex (m, equator)).val, tup [unary mark.val, List.ofFn (seed i).tags]] := by
    simp only [axisInput, hModeRead, hChoice, hRaw]
  rw [hInput, hAxisEq]

end QSampVerif.HNTest
