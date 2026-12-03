import Theorems.Lem_QSampVerif_RSPCompiledBellController
import Theorems.Lem_QSampVerif_RSPLoggedLabelCongruence

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval RSPMBQCSharedReplay

/-- On a full retained bank, the compact axes and answer bits enumerate
the original chronological protected labels. -/
theorem RetainedContinuation.banks_retainedLabels {r : ℕ} [NeZero r]
    (log : RSPAttemptLog) (hLength : log.retained.length = r*r) :
    let keep := hLength.ge
    log.retainedLabels = List.ofFn (fun i => (RetainedContinuation.axes log keep i,
      RetainedContinuation.labels log keep i)) := by
  intro keep
  apply List.ext_getElem
  · simp only [RSPAttemptLog.retainedLabels,List.length_map,List.length_reverse,List.length_ofFn,hLength]
  · intro i hi hj
    simp only [RSPAttemptLog.retainedLabels,List.getElem_map,List.getElem_ofFn,
      RetainedContinuation.axes,RetainedContinuation.labels,keptAtTagVertex,Equiv.apply_symm_apply,
      List.get_eq_getElem]

/-- At the original cut, reading the capped source words and Bell word
separately preserves the original accepted flag and full retained log. -/
theorem rspFrontRetained_bellReplay (S : QFHEScheme) (p : RSPPublicSetup) [NeZero p.side]
    (V : ClassicalVerifier) (x tape : Str) (history : Transcript)
    (hLen : 2*rspAttemptCount p.calibration p.modes.length p.defect+1 ≤ history.length) :
    let source := 2*rspAttemptCount p.calibration p.modes.length p.defect
    let old := (history.take source).map (fun row => row.2.take (V.msgBound x))
    let word := ((history.drop source).headD ([],[])).2.take (V.msgBound x)
    let raw := (history.take (source+1)).map (fun row => row.2.take (V.msgBound x))
    let decode := sourceFirstDecoder p.evalCode
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape old
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw = log ∧
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape raw =
      (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log word) := by
  intro source old word raw decode log
  have hSource : source < history.length := hLen
  have hWord : (history.drop source).headD ([],[]) = history[source] := by
    have hHead (rows : Transcript) : rows.headD ([],[]) = rows[0]?.getD ([],[]) := by cases rows <;> rfl
    rw [hHead,List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem hSource]
    rfl
  have hRaw : raw = old ++ [word] := by
    unfold raw old word
    rw [List.take_succ_eq_append_getElem hSource,hWord,List.map_append,List.map_cons,List.map_nil]
  rw [hRaw]
  apply frontLog_appendBell S p tape old word
  simp only [old,List.length_map,List.length_take,Nat.min_eq_left hSource.le,source]

end QSampVerif.HNTest.NativeMeasurement
