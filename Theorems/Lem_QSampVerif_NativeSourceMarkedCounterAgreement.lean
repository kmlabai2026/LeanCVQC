import Theorems.Lem_QSampVerif_NativeMarkedCounterReadout

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

variable {S : QFHEScheme} {κ L bits : ℕ}

private theorem rspMarkedCounters_abort_step (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
    (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad (i+1)).aborted =
      (C.aborted || report.newAbort C) := by
  intro C report
  change (report.advance C).aborted = _
  cases report <;> rfl

/-- Survival at the end of the source experiment certifies that every
original earlier active marked outcome passed its physical side guard. -/
theorem rspMarkedCounters_no_newAbort (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool)
    (hPass : (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad N).aborted = false)
    (i : ℕ) (hi : i < N) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val).newAbort C = false := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [rspMarkedCounters_abort_step] at hPass
    have hBoth := Bool.or_eq_false_iff.mp hPass
    by_cases he : i = n
    · subst i
      exact hBoth.2
    · exact ih hBoth.1 (by omega)

private theorem rspMarkedCounter_substitution (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let rank := rspIndexedMarkedKept C₀ modes.length d coins i
    rank = min modes.length C.keeps.val ∧
      (rank < modes.length →
        sourceSubstitution C.marks.val d (SourceCounters.nextTapeMark tape.marks C.keeps.val)
          (tape.familyAt C.keeps.val) = tape.substitution d rank) := by
  intro C rank
  have hKept : rank = min modes.length C.keeps.val := by
    have hLog := (rspIndexedMarkedCounters_log decode C₀ d modes coins reply tape bad expectedBad i).1
    change C.keeps.val = _ at hLog
    simp only [rank,rspIndexedMarkedKept,rspKeptIndices_count,hLog]
  refine ⟨hKept,?_⟩
  intro hBelow
  have hC : C.keeps.val < modes.length := by omega
  have hMarkers : C.marks.val = SourceCounters.tapeCount tape.marks C.keeps.val :=
    (rspIndexedMarkedCounters_tape decode C₀ d modes coins reply tape bad expectedBad i).1
  simpa only [hC,dif_pos,SourceCounters.nextTapeMark,RSPMarkedTape.familyAt] using
    (tape.substitution_online C rank hKept hMarkers).symm

/-- A reached retained slot with no selected family when one is
required forces the terminal source selector to reject. -/
theorem rspMarkedCounter_no_abort_policy (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool)
    (hPass : (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad N).aborted = false)
    (i : ℕ) (hi : i < N) (hKeep : rspIndexedChoice C₀ modes.length d coins i = true)
    (hBelow : rspIndexedMarkedKept C₀ modes.length d coins i < modes.length) :
    tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i) ≠ .abort := by
  intro hAbort
  let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
  have hSub :
      sourceSubstitution C.marks.val d (SourceCounters.nextTapeMark tape.marks C.keeps.val)
        (tape.familyAt C.keeps.val) = .abort :=
    ((rspMarkedCounter_substitution decode C₀ d modes coins reply tape bad expectedBad i).2 hBelow).trans hAbort
  have hNo := rspMarkedCounters_no_newAbort decode C₀ d N modes coins reply tape bad expectedBad hPass i hi
  change (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val).newAbort C = false at hNo
  simp only [rspIndexedMarkedCounterReport,hKeep,if_true,SourceMarkedReport.newAbort,hSub,Bool.true_eq_false] at hNo

/-- A selected paired family on a surviving marked history contributes
exactly the failure bit requested by that physical side. -/
theorem rspMarkedCounter_paired_failure (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool)
    (hPass : (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad N).aborted = false)
    (i : ℕ) (hi : i < N) (family : SourceDefectFamily) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let rank := rspIndexedMarkedKept C₀ modes.length d coins i
    rspIndexedChoice C₀ modes.length d coins i = true →
    rank < modes.length → tape.substitution d rank = .paired family →
      (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val).countedFailure C =
        expectedBad i := by
  intro C rank hKeep hBelow hPolicy
  have hSubstitution :
      sourceSubstitution C.marks.val d (SourceCounters.nextTapeMark tape.marks C.keeps.val)
        (tape.familyAt C.keeps.val) = .paired family :=
    ((rspMarkedCounter_substitution decode C₀ d modes coins reply tape bad expectedBad i).2 hBelow).trans hPolicy
  have hNo := rspMarkedCounters_no_newAbort decode C₀ d N modes coins reply tape bad expectedBad hPass i hi
  change (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val).newAbort C = false at hNo
  simp only [rspIndexedMarkedCounterReport,hKeep,if_true,SourceMarkedReport.newAbort,hSubstitution] at hNo
  simp only [rspIndexedMarkedCounterReport,hKeep,if_true,SourceMarkedReport.countedFailure,hSubstitution]
  simpa using hNo

/-- On an accepted history the measured failure count has one summand
for each reached retained position, with the physical selected side of
its active marked family. Later surplus preparation requests contribute zero. -/
theorem rspMarkedCounters_failureCount (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (sideBad : SourceDefectFamily → Bool)
    (hPass : (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad N).aborted = false)
    (hSide : ∀ i < N, ∀ f : SourceDefectFamily,
      rspIndexedChoice C₀ modes.length d coins i = true →
      rspIndexedMarkedKept C₀ modes.length d coins i < modes.length →
      tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i) = .paired f →
      expectedBad i = sideBad f) :
    (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad N).failures.val =
      ∑ k ∈ Finset.range (rspIndexedMarkedKept C₀ modes.length d coins N),
        match tape.substitution d k with
        | .paired f => (sideBad f).toNat
        | _ => 0 := by
  let K := modes.length
  let pick := rspIndexedChoice C₀ K d coins
  let rank := rspIndexedMarkedKept C₀ K d coins
  let count := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad
  let slot (k : ℕ) := match tape.substitution d k with
    | .paired f => (sideBad f).toNat
    | _ => 0
  have run (j : ℕ) (hj : j ≤ N) : (count j).failures.val = ∑ k ∈ Finset.range (rank j), slot k := by
    induction j with
    | zero =>
      rw [show rank 0 = 0 by simp [rank,rspIndexedMarkedKept,rspKeptIndices]]
      rfl
    | succ i ih =>
      have hOld := ih (Nat.le_of_succ_le hj)
      let C := count i
      let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
      have hCount := report.advance_failures C
        (rspIndexedMarkedCounters_tape decode C₀ d modes coins reply tape bad expectedBad i).2
      change (count (i+1)).failures.val = _ at hCount
      have hPolicy := rspMarkedCounter_substitution decode C₀ d modes coins reply tape bad expectedBad i
      change rank i = min K C.keeps.val ∧ _ at hPolicy
      rw [hCount,show C.failures.val = _ from hOld]
      by_cases hKeep : pick i = true ∧ rank i < K
      · have hRank : rank (i+1) = rank i+1 := by
          have hAppend := rspKeptIndices_succ pick K i
          change rspKeptIndices pick K (i+1) = (if (pick i && decide (rank i < K)) = true then
            rspKeptIndices pick K i ++ [i] else rspKeptIndices pick K i) at hAppend
          rw [if_pos (Bool.and_eq_true_iff.mpr ⟨hKeep.1,decide_eq_true hKeep.2⟩)] at hAppend
          change (rspKeptIndices pick K (i+1)).length = (rspKeptIndices pick K i).length + 1
          rw [hAppend]
          simp only [List.length_append,List.length_singleton]
        rw [hRank,Finset.sum_range_succ]
        have hSub := hPolicy.2 hKeep.2
        change sourceSubstitution C.marks.val d (SourceCounters.nextTapeMark tape.marks C.keeps.val)
          (tape.familyAt C.keeps.val) = tape.substitution d (rank i) at hSub
        cases he : tape.substitution d (rank i) with
        | paired f =>
          have hFailure := rspMarkedCounter_paired_failure decode C₀ d N modes coins reply tape bad expectedBad
            hPass i hj f hKeep.1 hKeep.2 he
          change report.countedFailure C = _ at hFailure
          rw [hFailure,hSide i hj f hKeep.1 hKeep.2 he]
          simp only [slot,he]
        | ideal | real | abort =>
          simp only [report,rspIndexedMarkedCounterReport,show rspIndexedChoice C₀ modes.length d coins i = true from hKeep.1,
            if_true,SourceMarkedReport.countedFailure,hSub,he,slot,Bool.toNat_false]
      · have hNoKeep : (pick i && decide (rank i < K)) ≠ true := by
          intro h
          have q := Bool.and_eq_true_iff.mp h
          exact hKeep ⟨q.1,of_decide_eq_true q.2⟩
        have hRank : rank (i+1) = rank i := by
          have hAppend := rspKeptIndices_succ pick K i
          change rspKeptIndices pick K (i+1) = (if (pick i && decide (rank i < K)) = true then
            rspKeptIndices pick K i ++ [i] else rspKeptIndices pick K i) at hAppend
          rw [if_neg hNoKeep] at hAppend
          exact congrArg List.length hAppend
        rw [hRank]
        have hFailure : report.countedFailure C = false := by
          by_cases ht : pick i = true
          · have hFull : ¬ C.keeps.val < K := by
              have hn : ¬rank i < K := fun h => hKeep ⟨ht,h⟩
              omega
            have hOff : SourceCounters.nextTapeMark tape.marks C.keeps.val = false :=
              dif_neg (show ¬ C.keeps.val < modes.length from hFull)
            simp only [report,rspIndexedMarkedCounterReport,show rspIndexedChoice C₀ modes.length d coins i = true from ht,
              if_true,SourceMarkedReport.countedFailure,hOff,sourceSubstitution,Bool.false_eq_true,if_false]
            by_cases hm : C.marks.val < d <;> simp [hm]
          · have hTest : rspIndexedChoice C₀ modes.length d coins i = false := Bool.eq_false_of_not_eq_true ht
            simp only [report,rspIndexedMarkedCounterReport,hTest,Bool.false_eq_true,if_false,SourceMarkedReport.countedFailure]
        rw [hFailure,Bool.toNat_false,add_zero]
  exact run N le_rfl

end QSampVerif.HNTest
