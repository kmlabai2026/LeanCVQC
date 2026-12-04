import Theorems.Lem_QSampVerif_NativeSourceHistoryStoppedPayoff

set_option autoImplicit false
set_option maxRecDepth 10600
set_option maxHeartbeats 3700000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval SourceMarkNativeTicket
open scoped Classical

private def rejectMarkedSide (policy : SourceSubstitution SourceDefectFamily) (observed expected : Bool) : Bool :=
  match policy with
  | .abort => true
  | .paired _ => observed != expected
  | .real | .ideal => false

private theorem newAbort_eq_side {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length) (bad expected : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expected i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expected i C.keeps.val
    report.newAbort C = rejectMarkedSide (rspIndexedMarkedPolicy C₀ d modes coins tape i) (bad i) (expected i) := by
  intro C report
  let K := modes.length
  let rank := rspIndexedMarkedKept C₀ K d coins i
  let chosen := rspIndexedChoice C₀ K d coins i
  have hkeep : rank = min K C.keeps.val := by
    have h := (rspIndexedMarkedCounters_log decode C₀ d modes coins reply tape bad expected i).1
    change C.keeps.val = _ at h
    unfold rank rspIndexedMarkedKept
    rw [rspKeptIndices_count,← h]
  change report.newAbort C = rejectMarkedSide (if chosen then tape.substitution d rank else .real) (bad i) (expected i)
  by_cases hc : chosen = true
  · have hReport : report = .keep (SourceCounters.nextTapeMark tape.marks C.keeps.val)
        (tape.familyAt C.keeps.val) (bad i) (expected i) := by
      unfold report rspIndexedMarkedCounterReport
      exact if_pos hc
    rw [hReport,if_pos hc]
    by_cases hr : rank < K
    · have hK : C.keeps.val < modes.length := by change C.keeps.val < K; omega
      have hMarks : C.marks.val = SourceCounters.tapeCount tape.marks C.keeps.val :=
        (rspIndexedMarkedCounters_tape decode C₀ d modes coins reply tape bad expected i).1
      have ht := tape.substitution_online C rank hkeep hMarks
      simp only [dif_pos hK] at ht
      simp only [SourceMarkedReport.newAbort,SourceCounters.nextTapeMark,RSPMarkedTape.familyAt,dif_pos hK]
      rw [← ht]
      cases tape.substitution d rank <;> rfl
    · have hK : ¬C.keeps.val < modes.length := by change ¬C.keeps.val < K; omega
      have hRank : ¬rank < modes.length := hr
      have hR : tape.substitution d rank = .real := by simp only [RSPMarkedTape.substitution,if_neg hRank]
      simp only [SourceMarkedReport.newAbort,SourceCounters.nextTapeMark,RSPMarkedTape.familyAt,dif_neg hK,hR,
        rejectMarkedSide,sourceSubstitution,Bool.false_eq_true,if_false]
      by_cases hm : C.marks.val < d
      · simp only [if_pos hm]
      · simp only [if_neg hm]
  · have ht : report = .test (rspIndexedWin decode C₀ d modes coins reply i) := by
      unfold report rspIndexedMarkedCounterReport
      exact if_neg hc
    rw [ht,if_neg hc]
    rfl

private theorem markedCounters_live_iff {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length) (bad expected : ℕ → Bool) (N : ℕ) :
    (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expected N).aborted = false ↔
      ∀ j < N, rejectMarkedSide (rspIndexedMarkedPolicy C₀ d modes coins tape j) (bad j) (expected j) = false := by
  induction N with
  | zero => simp [rspIndexedMarkedCounters]
  | succ i ih =>
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expected i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expected i C.keeps.val
    have hAbort : (report.advance C).aborted = (C.aborted || report.newAbort C) := by
      generalize report = p
      cases p <;> rfl
    change (report.advance C).aborted = false ↔ _
    rw [hAbort,Bool.or_eq_false_iff]
    have hNew : report.newAbort C = _ := newAbort_eq_side decode C₀ d modes coins reply tape bad expected i
    rw [hNew]
    change (C.aborted = false ∧ _) ↔ _
    rw [show C.aborted = false ↔ _ from ih]
    constructor
    · rintro ⟨hEarlier,hAt⟩ j hj
      by_cases h : j = i
      · exact h ▸ hAt
      · exact hEarlier j (by omega)
    · exact fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj),h i (Nat.lt_succ_self _)⟩

/-- The original terminal counter survives precisely when each original
marked reply chose the designated positive side and each active mark had
a family. This reads the measured bit before the reserved reply. -/
theorem NativeSourceHistoryInputs.live_iff_localSides {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (right : Bool) (decode : RSPFirstDecoder) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) :
    let coins := fun i => rspAttemptCoinsAt S κ L bits i x.original
    let policy := rspIndexedMarkedPolicy C₀ d modes coins x.tape
    (x.counters S right decode C₀ d κ L clip modes p).aborted = false ↔
      ∀ (i : Fin rounds), match policy i.val with
        | .abort => False
        | .paired family => (nativeArenaHistoryGet rounds p i.val i.isLt).2.1.1 =
            (if right then (sourceDefectPair family.2).2 else (sourceDefectPair family.2).1)
        | .real | .ideal => True := by
  intro coins policy
  have hx := markedCounters_live_iff decode C₀ d modes coins (scheduledHistoryReplies clip p) x.tape
    (scheduledHistoryBad p) (x.expected S right C₀ d κ L modes) rounds
  change (x.counters S right decode C₀ d κ L clip modes p).aborted = false ↔ _ at hx
  rw [hx]
  have hLocal (i : Fin rounds) : rejectMarkedSide (policy i.val) (scheduledHistoryBad p i.val)
      (x.expected S right C₀ d κ L modes i.val) = false ↔
      match policy i.val with
      | .abort => False
      | .paired family => (nativeArenaHistoryGet rounds p i.val i.isLt).2.1.1 =
          (if right then (sourceDefectPair family.2).2 else (sourceDefectPair family.2).1)
      | .real | .ideal => True := by
    let good := (nativeArenaHistoryGet rounds p i.val i.isLt).2.1.1
    have hBad : scheduledHistoryBad p i.val = !good := by unfold scheduledHistoryBad; rw [dif_pos i.isLt]
    have hExpected : x.expected S right C₀ d κ L modes i.val = markedPolicyRecord right (policy i.val) 2 := by
      unfold NativeSourceHistoryInputs.expected
      rw [dif_pos i.isLt]
    rw [hBad,hExpected]
    cases h : policy i.val with
    | real | ideal | abort => simp [rejectMarkedSide]
    | paired family =>
      change ((!good) != expectedBadSide right (some family)) = false ↔ _
      cases right <;> simp [expectedBadSide] <;> rfl
  exact ⟨fun h i => (hLocal i).mp (h i.val i.isLt),fun h j hj => (hLocal ⟨j,hj⟩).mpr (h ⟨j,hj⟩)⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
