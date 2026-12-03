import Theorems.Lem_QSampVerif_RSPMarkedDefectRecord

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFiniteChoice

/-- Payload of the native G/B record. The active bit is placed separately
by the stopped marking controller. -/
def markedDefectPayload (s : DefectSetting) : Str := markedDefectAxesCode s.1 ++ List.ofFn s.2

def markedDefectPayloadIndex : ((Fin 9 × Fin 3) ⊕ Fin 9) ≃ Fin 36 :=
  (Equiv.sumCongr markedDefectAxisIndex (Equiv.refl (Fin 9))).trans finSumFinEquiv

theorem markedDefectPayload_read (s : DefectSetting) (i : (Fin 9 × Fin 3) ⊕ Fin 9) :
    (markedDefectPayload s).getD (markedDefectPayloadIndex i).val false = defectRecordBit s (.inr i) := by
  rcases i with ⟨j,k⟩ | j
  · have hIndex : (markedDefectPayloadIndex (.inl (j,k))).val = (markedDefectAxisIndex (j,k)).val := rfl
    have hFirst : (markedDefectAxisIndex (j,k)).val < (markedDefectAxesCode s.1).length := by
      simpa only [markedDefectAxesCode, List.length_ofFn] using (markedDefectAxisIndex (j,k)).isLt
    have hBoth : (markedDefectAxisIndex (j,k)).val < (markedDefectPayload s).length := by
      rw [markedDefectPayload, List.length_append]
      omega
    dsimp only [markedDefectPayload] at hBoth ⊢
    rw [hIndex, List.getD_eq_getElem _ _ hBoth, List.getElem_append_left hFirst]
    rw [← List.getD_eq_getElem _ false hFirst, markedDefectAxesCode_read]
    rfl
  · have hIndex : (markedDefectPayloadIndex (.inr j)).val = 27 + j.val := rfl
    have hLen : (markedDefectAxesCode s.1).length = 27 := List.length_ofFn
    have hBoth : 27 + j.val < (markedDefectPayload s).length := by
      rw [markedDefectPayload, List.length_append, hLen, List.length_ofFn]
      omega
    dsimp only [markedDefectPayload] at hBoth ⊢
    rw [hIndex, List.getD_eq_getElem _ _ hBoth, List.getElem_append_right (by rw [hLen]; omega)]
    simp only [hLen, Nat.add_sub_cancel_left, List.getElem_ofFn, Fin.eta, defectRecordBit]

def markedDefectPayloadBits (s : DefectSetting) : Qubits 36 :=
  fun j => defectRecordBit s (.inr (markedDefectPayloadIndex.symm j))

theorem markedDefectPayload_eq_ofFn (s : DefectSetting) : markedDefectPayload s = List.ofFn (markedDefectPayloadBits s) := by
  have hLength : (markedDefectPayload s).length = 36 := by
    simp [markedDefectPayload, markedDefectAxesCode]
  apply List.ext_getElem
  · simp only [hLength, List.length_ofFn]
  · intro j hj hk
    let i : Fin 36 := ⟨j, hLength ▸ hj⟩
    rw [List.getElem_ofFn]
    change (markedDefectPayload s)[j] = markedDefectPayloadBits s i
    have h := markedDefectPayload_read s (markedDefectPayloadIndex.symm i)
    rw [Equiv.apply_symm_apply] at h
    exact (List.getD_eq_getElem (markedDefectPayload s) false hj).symm.trans h

/-- A uniform formatter produces the literal axes/label payload from the
actual marked first answer and the key/ciphertext of its selected request. -/
theorem rspMarkedIndexedDefectPayload_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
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
          markedDefectPayload (measured, markedDefectLabels label) := by
  obtain ⟨compile, hCompile, hc⟩ := rspMarkedIndexedDefectRecord_polytime hS reference
  obtain ⟨first, hFirst, h₀⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨second, hSecond, h₁⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => first (compile w) ++ second (compile w), (hFirst.comp hCompile).append (hSecond.comp hCompile), ?_⟩
  intro C₀ d κ L bits i modes tape code raw policy hC hd hK coins hRequest A kept actual measured label
  dsimp only
  rw [hc C₀ d κ L bits i modes tape code raw policy hC hd hK hRequest]
  exact congrArg₂ List.append (h₀ ![markedDefectAxesCode measured, markedDefectLabelCode label])
    (h₁ ![markedDefectAxesCode measured, markedDefectLabelCode label])

end QSampVerif.HNTest
