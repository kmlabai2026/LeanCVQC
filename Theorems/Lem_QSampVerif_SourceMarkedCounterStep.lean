import Theorems.Lem_QSampVerif_CounterComparison

set_option autoImplicit false

namespace QSampVerif

/-- The four possibilities for an actual retained source substitution. -/
inductive SourceSubstitution (F : Type*) where
  | ideal
  | real
  | abort
  | paired (family : F)
  deriving DecidableEq

/-- Marks continue to be recorded after the stop. The (d)-th marked call
still uses its selected family because the cutoff is read before the call. -/
def sourceSubstitution {F : Type*} (previousMarks budget : ℕ) (marked : Bool) (family : Option F) :
    SourceSubstitution F :=
  if previousMarks < budget then
    if marked then match family with
      | none => .abort
      | some f => .paired f
    else .ideal
  else .real

/-- A recorded attempt carries the actual test bit or, for a retained call,
the private mark, sampled family, coherent G/B flag, and selected side.
The G/B flag is consulted only when a family substitution is active. -/
inductive SourceMarkedReport (F : Type*) where
  | test (win : Bool)
  | keep (marked : Bool) (family : Option F) (bad expectedBad : Bool)

namespace SourceMarkedReport

variable {F : Type*} {n K d : ℕ}

def countedFailure (x : SourceCounters n K d) : SourceMarkedReport F → Bool
  | .test _ => false
  | .keep marked family bad _ =>
      match sourceSubstitution x.marks.val d marked family with
      | .paired _ => bad
      | _ => false

def newAbort (x : SourceCounters n K d) : SourceMarkedReport F → Bool
  | .test _ => false
  | .keep marked family bad expectedBad =>
      match sourceSubstitution x.marks.val d marked family with
      | .abort => true
      | .paired _ => bad != expectedBad
      | _ => false

def marked : SourceMarkedReport F → Bool
  | .test _ => false
  | .keep b _ _ _ => b

def attempt (x : SourceCounters n K d) (o : SourceMarkedReport F) : SourceAttempt :=
  match o with
  | .test b => if b then .testWin else .testLoss
  | .keep .. => if countedFailure x o then .keepFailure else .keep

private theorem failure_active (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (h : countedFailure x o = true) : marked o = true ∧ x.marks.val < d := by
  cases o with
  | test b => contradiction
  | keep b family bad wanted =>
    by_cases hBelow : x.marks.val < d
    · cases b
      · simp [countedFailure, sourceSubstitution, hBelow] at h
      · exact ⟨rfl, hBelow⟩
    · simp [countedFailure, sourceSubstitution, hBelow] at h

/-- The chronological counter update records the chosen test/keep branch,
the full active G/B outcome, and an absorbing abort without ever counting a
failure beyond the given defect budget. -/
def advance (x : SourceCounters n K d) (o : SourceMarkedReport F) : SourceCounters (n + 1) K d :=
  let inc : Fin (K + 1) := ⟨min K (x.marks.val + (marked o).toNat), Nat.lt_succ_of_le (min_le_left ..)⟩
  let failed : Fin (d + 1) := ⟨min d (x.failures.val + (countedFailure x o).toNat), Nat.lt_succ_of_le (min_le_left ..)⟩
  let abort := x.aborted || newAbort x o
  match o with
  | .test win => ⟨x.tests.succ, if win then x.wins.succ else x.wins.castSucc, x.keeps.castSucc, inc, failed, abort⟩
  | .keep .. => ⟨x.tests.castSucc, x.wins.castSucc, x.keeps.succ, inc, failed, abort⟩

theorem advance_marks (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (hFresh : marked o = true → x.marks.val < K) :
    (advance x o).marks.val = x.marks.val + (marked o).toNat := by
  have ho : (advance x o).marks.val = min K (x.marks.val + (marked o).toNat) := by cases o <;> rfl
  rw [ho, min_eq_right]
  cases hm : marked o
  · simp only [Bool.toNat_false, add_zero]
    exact Nat.le_of_lt_succ x.marks.isLt
  · simpa only [Bool.toNat_true] using Nat.succ_le_of_lt (hFresh hm)

theorem advance_failures (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (hInvariant : x.failures.val ≤ x.marks.val) :
    (advance x o).failures.val = x.failures.val + (countedFailure x o).toNat := by
  have ho : (advance x o).failures.val = min d (x.failures.val + (countedFailure x o).toNat) := by cases o <;> rfl
  rw [ho, min_eq_right]
  cases hf : countedFailure x o
  · simp only [Bool.toNat_false, add_zero]
    exact Nat.le_of_lt_succ x.failures.isLt
  · have hi := (failure_active x o hf).2
    simp only [Bool.toNat_true]
    omega

theorem advance_failure_invariant (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (hInvariant : x.failures.val ≤ x.marks.val) (hFresh : marked o = true → x.marks.val < K) :
    (advance x o).failures.val ≤ (advance x o).marks.val := by
  rw [advance_failures x o hInvariant, advance_marks x o hFresh]
  cases hf : countedFailure x o
  · simp only [Bool.toNat_false, add_zero]
    exact hInvariant.trans (Nat.le_add_right ..)
  · rw [(failure_active x o hf).1]
    exact Nat.add_le_add_right hInvariant 1

theorem advance_lawful (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (hInvariant : x.failures.val ≤ x.marks.val) (hFresh : marked o = true → x.marks.val < K) :
    x.Lawful (attempt x o) (advance x o) := by
  have hMarks : x.marks ≤ (advance x o).marks := by
    change x.marks.val ≤ (advance x o).marks.val
    rw [advance_marks x o hFresh]
    omega
  have hAbort : (advance x o).aborted = (x.aborted || newAbort x o) := by cases o <;> rfl
  have hAbsorbing (h : x.aborted = true) : (advance x o).aborted = true := by rw [hAbort, h]; rfl
  have hFailures := advance_failures x o hInvariant
  cases o with
  | test win =>
    cases win
    · exact ⟨rfl, rfl, rfl, hFailures, hMarks, hAbsorbing⟩
    · exact ⟨rfl, rfl, rfl, hFailures, hMarks, hAbsorbing⟩
  | keep marked family bad wanted =>
    cases hf : countedFailure x (.keep marked family bad wanted)
    · have he : attempt x (.keep marked family bad wanted) = .keep := by simp [attempt, hf]
      rw [he]
      exact ⟨rfl, rfl, rfl, by simpa only [hf, Bool.toNat_false] using hFailures, hMarks, hAbsorbing⟩
    · have he : attempt x (.keep marked family bad wanted) = .keepFailure := by simp [attempt, hf]
      rw [he]
      exact ⟨rfl, rfl, rfl, by simpa only [hf, Bool.toNat_true] using hFailures, hMarks, hAbsorbing⟩

end SourceMarkedReport

end QSampVerif
