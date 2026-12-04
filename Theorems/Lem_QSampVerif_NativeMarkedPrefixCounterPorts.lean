import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterEvent
import Theorems.Lem_QSampVerif_RSPNativeMarkedAbortCarry

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout NativeTapeTemplate MarkedRuntimeAttempt Turing HonestSourceEval

/-- The event word is gathered from the physical seed and all completed
raw and signed-outcome records, with a blank abort bit at clock zero. -/
def markedPrefixCounterWord {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (i C₀ d κ L bits clip : ℕ)
    (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (marks : Fin modes.length → Fin extra) (zero : Fin extra) (code input : Str) :
    Template (arenaWidth n N extra) :=
  rspMarkedCounterTemplate
    (rspCounterTemplate (seed.trans (arenaTail n N extra)) (rawReplyRows A i) clip C₀ d κ L bits i modes code input)
    (List.ofFn (fun j => arenaTail n N extra (marks j))) (markedFailureWires n N extra i)
    (prefixAbortWire n N extra zero i)

private theorem markedCounter_tail_ne_core (n N extra : ℕ) (j : Fin extra) (k : Fin n) :
    arenaTail n N extra j ≠ arenaCore n N extra k := by
  intro h
  have hv := congrArg Fin.val h
  change n+326*N+j.val = k.val at hv
  omega

private theorem markedCounter_outcome_ne_core (n N extra : ℕ) (i : Fin N) (w : NativeMarkedOutcome.Wire)
    (hw : w ≠ .good) (k : Fin n) :
    attemptPlacement n N extra i (outcome n w) ≠ arenaCore n N extra k := by
  rw [← attemptPlacement_core n N extra i k]
  intro h
  apply (kept n).outcomeOff w hw
  exact ⟨regularTagInputWire n k,(attemptPlacement n N extra i).injective h.symm⟩

private theorem markedCounter_reply_off_core {n N extra : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (row : List (Fin (arenaWidth n N extra)))
    (hRow : row ∈ rawReplyRows A i) (wire : Fin (arenaWidth n N extra)) (hWire : wire ∈ row) (k : Fin n) :
    wire ≠ arenaCore n N extra k := by
  unfold rawReplyRows at hRow
  obtain ⟨j,_,hRow⟩ := List.mem_flatMap.mp hRow
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl
  · obtain ⟨l,hl⟩ := List.mem_ofFn.mp hWire
    rw [← hl]
    exact markedCounter_tail_ne_core _ _ _ _ k
  · obtain ⟨l,hl⟩ := List.mem_ofFn.mp hWire
    rw [← hl]
    exact markedCounter_tail_ne_core _ _ _ _ k

/-- The compiled common counter event does not modify its value when
the actual prover payload is replaced. Only the physical protected
tape, reply banks, failure history and abort carrier are read. -/
theorem markedPrefixCounterWord_payload_free {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (i C₀ d κ L bits clip : ℕ)
    (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (marks : Fin modes.length → Fin extra) (zero : Fin extra) (code input : Str)
    (V : ClassicalVerifier) (hClip : V.msgBound input = clip)
    (x : Qubits (arenaWidth n N extra)) (v : Qubits n) :
    let w := markedPrefixCounterWord A i C₀ d κ L bits clip modes seed marks zero code input
    instantiate (Steane.replaceBits (arenaCore n N extra) x v) w = instantiate x w := by
  have hOld (x : Qubits (arenaWidth n N extra)) (v : Qubits n) :
      let w := rspCounterTemplate (seed.trans (arenaTail n N extra)) (rawReplyRows A i)
        clip C₀ d κ L bits i modes code input
      instantiate (Steane.replaceBits (arenaCore n N extra) x v) w = instantiate x w :=
    rspCounterTemplate_payload_free _ _ _ _ _ _ _ _ _ _ _ _ V hClip _
      (fun j k => markedCounter_tail_ne_core n N extra (seed j) k)
      (markedCounter_reply_off_core A i) x v
  intro w
  apply rspMarkedCounterTemplate_payload_free _ _ _ _ _ hOld _ _ _ x v
  · intro a ha k
    obtain ⟨j,h⟩ := List.mem_ofFn.mp ha
    rw [← h]
    exact markedCounter_tail_ne_core _ _ _ _ k
  · intro a ha k
    unfold markedFailureWires at ha
    obtain ⟨j,_,h⟩ := List.mem_map.mp ha
    rw [← h]
    exact markedCounter_outcome_ne_core _ _ _ j .failure (by decide) k
  · intro k
    cases i with
    | zero => exact markedCounter_tail_ne_core n N extra zero k
    | succ i =>
      simp only [prefixAbortWire]
      by_cases hi : i < N
      · rw [dif_pos hi]
        exact markedCounter_outcome_ne_core _ _ _ ⟨i,hi⟩ .abortNext (by decide) k
      · rw [dif_neg hi]
        exact markedCounter_tail_ne_core n N extra zero k

/-- The single executable output word for any occupied marked prefix
uses its exact typed counters once the local physical failure and abort
records are read from their chronological placements. -/
theorem markedPrefixCounterWord_machine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {n N extra seedWidth : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i C₀ d κ L bits clip : ℕ)
        (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
        (marks : Fin modes.length → Fin extra) (zero : Fin extra) (code input : Str)
        (V : ClassicalVerifier) (_hClip : V.msgBound input = clip) (_hi : i ≤ N)
        (x : Qubits (arenaWidth n N extra)) (tape : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → (∀ j, x (arenaTail n N extra (marks j)) = tape.marks j) →
        x (arenaTail n N extra zero) = false →
        let coins := fun t => rspAttemptCoinsAt S κ L bits t (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
        let decode := sourceFirstDecoder code
        let Counts t := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) t x
        (∀ j < i, outcomeRead x .failure j =
          (rspIndexedMarkedCounterReport decode C₀ d modes coins (rawReply A clip x) tape
            (fun t => !goodHistoryRead x t) (outcomeRead x .expectedBad) j (Counts j).keeps.val).countedFailure (Counts j)) →
        (∀ j < i, outcomeRead x .abortNext j = (Counts (j+1)).aborted) →
        f (instantiate x (markedPrefixCounterWord A i C₀ d κ L bits clip modes seed marks zero code input)) =
          rspMarkedCounterWord (min modes.length (Counts i).keeps.val) (Counts i).tests.val (Counts i).wins.val
            (Counts i).marks.val (Counts i).failures.val (Counts i).aborted := by
  obtain ⟨f,⟨M⟩,hM⟩ := nativeMarkedCounterOfTape_program hS
  refine ⟨f,M,?_⟩
  intro n N extra seedWidth A i C₀ d κ L bits clip modes seed marks zero code input V hClip hi x tape
    hC hd hK hMarks hZero coins decode Counts hFailure hAbort
  have hFailures := nativeMarkedFailureWires_tally A i hi decode C₀ d κ L bits clip modes seed x tape hFailure
  have hAborted := prefixAbortWire_read A zero i hi decode C₀ d κ L bits clip modes seed tape x hZero hAbort
  have h := hM A i hi C₀ d κ L bits clip modes seed marks (markedFailureWires n N extra i)
    (prefixAbortWire n N extra zero i) code input V hClip x tape hC hd hK hMarks hFailures hAborted
  let log := rspIndexedLog decode C₀ d modes coins (rawReply A clip x) i
  obtain ⟨_,hTest,hWin,hKept⟩ := rspIndexedMarkedCounters_log decode C₀ d modes coins (rawReply A clip x) tape
    (fun t => !goodHistoryRead x t) (outcomeRead x .expectedBad) i
  change f (instantiate x (markedPrefixCounterWord A i C₀ d κ L bits clip modes seed marks zero code input)) =
    rspMarkedCounterWord log.retained.length log.tests log.wins (Counts i).marks.val (Counts i).failures.val (Counts i).aborted at h
  change (Counts i).tests.val = log.tests at hTest
  change (Counts i).wins.val = log.wins at hWin
  change log.retained.length = min modes.length (Counts i).keeps.val at hKept
  rw [hKept,← hTest,← hWin] at h
  exact h

end QSampVerif.HNTest.NativeLabel
