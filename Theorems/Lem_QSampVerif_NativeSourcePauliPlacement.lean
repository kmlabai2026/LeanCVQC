import Theorems.Lem_QSampVerif_HNNativeResponsePlacement
import Theorems.Lem_QSampVerif_NativeParityReflection
import Theorems.Lem_QSampVerif_HNCompiledPauliWord

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli

private theorem reportMask_map_cast {g k d : ℕ} (h : k = d) (u : Qubits g) :
    (reportMask (w := k) u).map (Fin.cast h) = reportMask (w := d) u := by
  subst d
  have he : (Fin.cast rfl : Fin k → Fin k) = id := funext fun _ => Fin.ext rfl
  rw [he,List.map_id_fun]
  rfl

/-- The ordered parity mask of a placed original response still reads
the same report positions, including repetitions. -/
theorem placeSourceRound_pauliBasisWord {k d g : ℕ} (e : Fin k ↪ Fin d) (he : StrictMono e)
    (B : RoundStep k) (W : Axis) (a : Qubits g) :
    pauliBasisWord (placeSourceRound e B) W a = Steane.embedCircuit e (pauliBasisWord B W a) := by
  let R := placeSourceRound e B
  let mask := reportMask (w := B.outW.length) a
  let other := reportMask (w := R.outW.length) a
  let hLen : R.outW.length = B.outW.length := placeSourceRound_report_length e B
  have hMask : other = mask.map (Fin.cast hLen.symm) := (reportMask_map_cast hLen.symm a).symm
  change R.nativeParityReflection (pureBasisCode g W) other = Steane.embedCircuit e (B.nativeParityReflection _ mask)
  apply RoundStep.nativeParityReflection_embed_of_response _ _ _ _ _ _ (placeSourceRound_nativeResponse e he B _)
  rw [hMask,List.map_map,List.map_map]
  apply congrArg (fun f => mask.map f)
  funext i
  change (B.outW.map e).get (Fin.cast hLen.symm i) = e (B.outW.get i)
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

theorem placeSourceRound_pauliNormalWord {k d g : ℕ} (e : Fin k ↪ Fin d) (he : StrictMono e)
    (B : RoundStep k) (w : Fin g → ExtendedPauliLetter) :
    pauliNormalWord (placeSourceRound e B) w = Steane.embedCircuit e (pauliNormalWord B w) := by
  simp only [pauliNormalWord,native_embedCircuit_append,placeSourceRound_pauliBasisWord e he]

theorem placeSourceRound_pauliPhaseWord {k d g : ℕ} (e : Fin k ↪ Fin d) (he : StrictMono e)
    (B : RoundStep k) (i : Fin g) :
    pauliPhaseWord (placeSourceRound e B) i = Steane.embedCircuit e (pauliPhaseWord B i) := by
  simp only [pauliPhaseWord,native_embedCircuit_append,placeSourceRound_pauliBasisWord e he]

end QSampVerif.HNTest.NativeLabel
