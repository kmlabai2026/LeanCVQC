import Theorems.Lem_QSampVerif_RSPSyntheticAttemptRows
import Theorems.Lem_QSampVerif_RSPNativePairedPrefixReplay

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement NativeFixedTranscript

/-- The original outgoing strings are unused in the replaced source
history. The genuine measured Bell reply remains in its original slot. -/
def rspSyntheticPrefix (rows : List (Str × Str)) (bell : Str) : Transcript :=
  rows.flatMap (fun row => [([],row.2),([],[])])++[([],bell)]

/-- The ordinary source attempt score passes on an all-kept realization.
Its acceptance is exactly the Bell test read from the genuine report. -/
theorem rspVerifierAccepted_eq_tag_of_allKeeps (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) (bell : Str) :
    let N := rspAttemptCount C₀ modes.length d
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
    raw.length = 2*N → log.tests = 0 → log.wins = 0 → log.retained.length = modes.length →
    rspVerifierAccepted S κ L bits C₀ d r modes decode tape (raw++[bell]) = rspTagReplyAccepted r log bell := by
  intro N log hLen hTests hWins hRetained
  have hTake : (raw++[bell]).take (2*N) = raw := by rw [← hLen,List.take_append_length]
  have hGet : (raw++[bell]).getD (2*N) [] = bell := by
    rw [← hLen,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hLength' : (raw++[bell]).length = 2*N+1 := by simp only [List.length_append,hLen,List.length_singleton]
  have hChecks : rspAttemptChecks C₀ d modes.length log = true := by
    unfold rspAttemptChecks
    rw [hRetained,hTests,hWins]
    simp [rspScoreAccepted,rspScoreDecisionOfCounts]
  change (decide ((raw++[bell]).length = 2*N+1) &&
      rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N))) &&
      rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N)))
        ((raw++[bell]).getD (2*N) [])) = _
  rw [hTake,hGet,hLength',show rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw) = true from hChecks]
  simp only [decide_true,Bool.true_and]
  rfl

/-- The deterministic synthetic view built from selected independent
advice entries has the genuine source clock and later tape, accepts
exactly on the retained-label Bell test, and realizes all selected labels. -/
theorem RSPPreparedSourceAdvice.syntheticPrefix_exact {S : QFHEScheme} {κ L cap bits C₀ d r : ℕ} [NeZero r]
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (modes : List RSPComputationMode)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9) (later bell : Str)
    (hK : modes.length ≤ rspAttemptCount C₀ modes.length d) (hSeed : rspChoosePreparation C₀ modes.length d seed = true)
    (hModes : ∀ i : Fin modes.length, ∃ θ : Fin 4, modes[i].axis θ = axes i 0)
    (hBell : bell.length ≤ cap) :
    let N := rspAttemptCount C₀ modes.length d
    let rows := A.attemptRows (N := N) seed modes axes labels
    let tape := rows.flatMap Prod.fst++later
    let hist := rspSyntheticPrefix rows bell
    let raw := hist.map (fun row => row.2.take cap)
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder sourceCircuit.code) tape raw
    hist.length = 2*N+1 ∧ tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧
    (∀ row ∈ rows, row.2.length ≤ cap) ∧ log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) ∧
    rspVerifierAccepted S κ L bits C₀ d r modes (sourceFirstDecoder sourceCircuit.code) tape raw = rspTagReplyAccepted r log bell := by
  intro N rows tape hist raw log
  obtain ⟨_,hTape,hRawLen,hFields,hTests,hWins,hLog⟩ := A.attemptRows_exact seed modes axes labels later hK hSeed hModes
  let pre := rows.flatMap (fun row => [row.2,[]])
  let source := rows.flatMap (fun row => [(([] : Str),row.2),([],[])])
  let old := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder sourceCircuit.code) tape pre
  have hReplies : source.map (fun row => row.2.take cap) = pre := by
    simp only [source,pre,List.map_flatMap]
    apply List.flatMap_congr
    intro row hrow
    simp only [List.map_cons,List.map_nil,List.take_nil,List.take_of_length_le (hFields row hrow)]
  have hRaw : raw = pre++[bell] := by
    change (source++[([],bell)]).map (fun row : Str × Str => row.2.take cap) = _
    rw [List.map_append,hReplies]
    simp only [List.map_cons,List.map_nil,List.take_of_length_le hBell]
  have hHistLen : hist.length = 2*N+1 := by
    have hLen : raw.length = hist.length := List.length_map _
    rw [← hLen,hRaw,List.length_append,List.length_singleton]
    exact congrArg (·+1) hRawLen
  have hRetained : old.retained.length = modes.length := by
    have h := congrArg List.length hLog
    simpa only [RSPAttemptLog.retainedLabels,List.length_map,List.length_reverse,List.length_ofFn] using h
  have hOldLog : log = old := by
    change rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder sourceCircuit.code) tape raw = old
    rw [← rspVerifierPrefixLog_takeBeforeTag S κ L bits C₀ d modes (sourceFirstDecoder sourceCircuit.code) tape raw N
      (by rw [show raw.length = hist.length from List.length_map _,hHistLen])]
    rw [hRaw,← hRawLen,List.take_append_length]
  refine ⟨hHistLen,hTape,hFields,?_,?_⟩
  · exact (congrArg RSPAttemptLog.retainedLabels hOldLog).trans hLog
  · rw [hRaw,hOldLog]
    exact rspVerifierAccepted_eq_tag_of_allKeeps S κ L bits C₀ d r modes (sourceFirstDecoder sourceCircuit.code) tape pre bell
      hRawLen hTests hWins hRetained

end QSampVerif.HNTest
