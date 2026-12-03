import Theorems.Lem_QSampVerif_RSPMarkedStaticRequest
import Theorems.Lem_QSampVerif_RSPNativeMarkedAcceptance

set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- Read the original test result or the observed marked outcome, using
only the next unused slot of the private marked tape. -/
def rspIndexedMarkedCounterReport (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i kept : ℕ) : SourceMarkedReport SourceDefectFamily :=
  if rspIndexedChoice C₀ modes.length d coins i then
    .keep (SourceCounters.nextTapeMark tape.marks kept) (tape.familyAt kept) (bad i) (expectedBad i)
  else .test (rspIndexedWin decode C₀ d modes coins reply i)

/-- All keep outcomes count in the drift experiment. The verifier uses only
its first prescribed number of keeps to allocate preparation positions. -/
def rspIndexedMarkedCounters (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) : (i : ℕ) → SourceCounters i modes.length d
  | 0 => ⟨0, 0, 0, 0, 0, false⟩
  | i + 1 =>
    let old := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i old.keeps.val).advance old

private theorem filterLength_succ (f : ℕ → Bool) (i : ℕ) :
    ((List.range (i + 1)).filter f).length = ((List.range i).filter f).length + (f i).toNat := by
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f i <;> simp [h]

private theorem rspIndexedWin_false_of_keep (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ)
    (h : rspIndexedChoice C₀ modes.length d coins i = true) : rspIndexedWin decode C₀ d modes coins reply i = false := by
  have hc : rspChoosePreparation C₀ modes.length d (coins i).keep = true := h
  simp [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, hc]

/-- The real verifier log has the same test and win readout, and retains
exactly the capped keep count. -/
theorem rspIndexedMarkedCounters_log (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let log := rspIndexedLog decode C₀ d modes coins reply i
    C.keeps.val = ((List.range i).filter (rspIndexedChoice C₀ modes.length d coins)).length ∧
      C.tests.val = log.tests ∧ C.wins.val = log.wins ∧ log.retained.length = min modes.length C.keeps.val := by
  let choose := rspIndexedChoice C₀ modes.length d coins
  let win := rspIndexedWin decode C₀ d modes coins reply
  have hCounts (j : ℕ) :
      let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad j
      C.keeps.val = ((List.range j).filter choose).length ∧
        C.tests.val = ((List.range j).filter (fun k => !choose k)).length ∧
        C.wins.val = ((List.range j).filter win).length := by
    induction j with
    | zero => simp [rspIndexedMarkedCounters]
    | succ j ih =>
      let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad j
      obtain ⟨hKeep, hTest, hWin⟩ := ih
      change C.keeps.val = _ at hKeep
      change C.tests.val = _ at hTest
      change C.wins.val = _ at hWin
      rw [show rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad (j + 1) =
        (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad j C.keeps.val).advance C by rfl]
      rw [filterLength_succ, filterLength_succ, filterLength_succ]
      have hChoose : rspIndexedChoice C₀ modes.length d coins j = choose j := rfl
      simp only [rspIndexedMarkedCounterReport, hChoose]
      cases hc : choose j
      · have he : rspIndexedWin decode C₀ d modes coins reply j = win j := rfl
        rw [he]
        cases hw : win j <;>
          simp [SourceMarkedReport.advance, ← hKeep, ← hTest, ← hWin]
      · have hw : rspIndexedWin decode C₀ d modes coins reply j = false :=
          rspIndexedWin_false_of_keep decode C₀ d modes coins reply j hc
        have hw' : win j = false := hw
        simp [hw', SourceMarkedReport.advance, ← hKeep, ← hTest, ← hWin]
  obtain ⟨hKeep, hTest, hWin⟩ := hCounts i
  refine ⟨hKeep, hTest, hWin, ?_⟩
  simp only [rspIndexedLog, List.length_reverse, List.length_map, rspKeptIndices_count, hKeep, choose]

private theorem report_fresh (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) (C : SourceCounters i modes.length d)
    (hOld : C.marks.val = SourceCounters.tapeCount tape.marks C.keeps.val) :
    (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val).marked = true →
      C.marks.val < modes.length := by
  intro h
  unfold rspIndexedMarkedCounterReport at h
  split at h
  · have hm : SourceCounters.nextTapeMark tape.marks C.keeps.val = true := h
    have hb := SourceCounters.tapeCount_le tape.marks (C.keeps.val + 1)
    rw [SourceCounters.tapeCount_succ, hm, Bool.toNat_true, ← hOld] at hb
    omega
  · cases h

theorem rspIndexedMarkedCounters_tape (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    C.marks.val = SourceCounters.tapeCount tape.marks C.keeps.val ∧ C.failures.val ≤ C.marks.val := by
  induction i with
  | zero => simp [rspIndexedMarkedCounters, SourceCounters.tapeCount_zero]
  | succ i ih =>
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
    change (report.advance C).marks.val = SourceCounters.tapeCount tape.marks (report.advance C).keeps.val ∧
      (report.advance C).failures.val ≤ (report.advance C).marks.val
    refine ⟨SourceCounters.advance_marks_eq_tapeCount C tape.marks report ih.1 ?_,
      report.advance_failure_invariant C ih.2 (report_fresh decode C₀ d modes coins reply tape bad expectedBad i C ih.1)⟩
    dsimp only [report, rspIndexedMarkedCounterReport]
    by_cases h : rspIndexedChoice C₀ modes.length d coins i = true
    · rw [if_pos h]
    · rw [if_neg h]
      trivial

theorem rspIndexedMarkedCounters_lawful (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
    C.Lawful (report.attempt C) (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad (i+1)) := by
  dsimp only
  let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
  let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
  have hOld := rspIndexedMarkedCounters_tape decode C₀ d modes coins reply tape bad expectedBad i
  exact report.advance_lawful C hOld.2 (report_fresh decode C₀ d modes coins reply tape bad expectedBad i C hOld.1)

/-- Using all keeps in the weighted process and using only allocated keeps
in the original terminal verifier give the same shortage and score bit. -/
theorem rspIndexedMarkedCounters_accept (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    rspMarkedAccepted C₀ modes.length d C.keeps.val C.tests.val C.wins.val C.aborted =
      (!C.aborted && rspAttemptChecks C₀ d modes.length (rspIndexedLog decode C₀ d modes coins reply i)) := by
  dsimp only
  obtain ⟨_, hTest, hWin, hKept⟩ := rspIndexedMarkedCounters_log decode C₀ d modes coins reply tape bad expectedBad i
  rw [← rspMarkedAccepted_eq_original, hTest, hWin, hKept]
  simp [rspMarkedAccepted]

end QSampVerif.HNTest
