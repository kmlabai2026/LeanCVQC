import Theorems.Lem_QSampVerif_NativeSourceTapeAttemptLayout
import Theorems.Lem_QSampVerif_NativeSourceTapeFixedDiagnosis
import Theorems.Lem_QSampVerif_NativeSourceTapePhaseBlock

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeTapeTemplate
open scoped Classical

/-- The actual local diagnosis reads the original first raw response
while its second reply, new answer, and private work are still blank. -/
theorem nativeSourceCanonicalDiagnosis_ready {S : QFHEScheme} {κ level bits n : ℕ}
    (first : RoundStep n) (s work : ℕ) (axes : SourceAxisRequest) (coins : RSPAttemptCoins S κ level bits)
    (code : Str) (f : Str → Str)
    (hDecode : ∀ {width : ℕ} (raw : Template width) (a : Qubits width),
      let secret := (S.gen κ level (List.ofFn coins.keygen)).1
      let packet := rspAttemptFirstPacket (.prepare axes) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code packet raw)) =
        markedDefectPayload (axes,markedDefectLabels
          (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins (instantiate a raw)))) :
    let r := first.outW.length
    let L := nativeSourceAttemptProgramLayout r s work
    let a := nativeSourceAttemptSeed r s work
    let raw := nativeSourceAttemptFirstTemplate r s
    let secret := (S.gen κ level (List.ofFn coins.keygen)).1
    let packet := rspAttemptFirstPacket (.prepare axes) coins
    let w := nativeSourceFixedDiagnosisTemplate axes secret code packet raw
    ∀ u : Qubits r,
      let b := Steane.replaceBits (nativeSourceAttemptFirstRaw r s work) a u
      (∀ j, b (L.work j) = false) ∧ b (nativeSourceAttemptActive r s work) = true ∧
      (∀ j, b (nativeSourceAttemptScratch r s work j) = false) ∧
      (∀ j, b (nativeSourceAttemptAnswer r s work j) = false) ∧
      (∀ j, b (nativeSourceAttemptSecondRaw r s work j) = false) ∧
      f (instantiate (b ∘ L.source) w) = markedDefectPayload (axes,
        preparationBits (oldSourceLabel S κ level first axes (sourceFirstDecoder code) (coins.keygen,coins.encrypt,u))) := by
  intro r L a raw secret packet w u b
  let widths := nativeSourceAttemptSlices r s work
  have hOutside (j : Fin 6) (hFirst : j ≠ 0) (hActive : j ≠ 3) (i : Fin (widths j)) :
      b (nativeSourceTapeSlice widths j i) = false :=
    (Steane.replaceBits_outside _ _ _ _ (nativeSourceTapeSlice_off widths hFirst i)).trans
      (nativeSourceAttemptSeed_blank r s work j hActive i)
  have hActive : b (nativeSourceAttemptActive r s work) = true :=
    (Steane.replaceBits_outside _ _ _ _ (nativeSourceTapeSlice_off widths (by decide : (3 : Fin 6) ≠ 0) _)).trans
      (nativeSourceAttemptSeed_read r s work)
  refine ⟨hOutside 5 (by decide) (by decide),hActive,hOutside 4 (by decide) (by decide),
    hOutside 2 (by decide) (by decide),hOutside 1 (by decide) (by decide),?_⟩
  have hRaw : instantiate (b ∘ L.source) raw = List.ofFn u := by
    change instantiate (b ∘ (nativeSourceAttemptProgramLayout r s work).source)
      (nativeSourceAttemptFirstTemplate r s) = _
    rw [nativeSourceAttemptFirstTemplate_value]
    exact congrArg List.ofFn (funext (Steane.replaceBits_inside _ _ _))
  have hPayload := hDecode raw (b ∘ L.source)
  simp only [hRaw,nativeSourceFixedDiagnosis_labels first axes coins code u] at hPayload
  exact hPayload

end QSampVerif.HNTest.NativeLabel
