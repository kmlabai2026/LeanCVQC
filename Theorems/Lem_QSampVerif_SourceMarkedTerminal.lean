import Theorems.Lem_QSampVerif_SourceMarkedCounterStep

set_option autoImplicit false

namespace QSampVerif.SourceCounters

open scoped BigOperators

/-- Count the presampled marks at positions already reached. The finite
index keeps later reported keeps outside the reserved retained positions. -/
def tapeCount {K : ℕ} (tape : Fin K → Bool) (keeps : ℕ) : ℕ :=
  ∑ i : Fin K, if i.val < keeps then (tape i).toNat else 0

theorem tapeCount_le {K : ℕ} (tape : Fin K → Bool) (keeps : ℕ) : tapeCount tape keeps ≤ K :=
  calc
    _ ≤ ∑ _ : Fin K, 1 := Finset.sum_le_sum fun i _ => by
      split_ifs
      · cases tape i <;> decide
      · exact Nat.zero_le 1
    _ = K := by simp

def nextTapeMark {K : ℕ} (tape : Fin K → Bool) (keeps : ℕ) : Bool :=
  if h : keeps < K then tape ⟨keeps, h⟩ else false

theorem tapeCount_succ {K : ℕ} (tape : Fin K → Bool) (keeps : ℕ) :
    tapeCount tape (keeps + 1) = tapeCount tape keeps + (nextTapeMark tape keeps).toNat := by
  unfold tapeCount nextTapeMark
  by_cases h : keeps < K
  · have hSum : (∑ i : Fin K, if i = ⟨keeps, h⟩ then (tape i).toNat else 0) =
        (tape ⟨keeps, h⟩).toNat := by simp
    rw [dif_pos h, ← hSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = ⟨keeps, h⟩
    · subst i
      simp
    · have hne : i.val ≠ keeps := fun he => hi (Fin.ext he)
      have hin : i.val < keeps + 1 ↔ i.val < keeps := by omega
      simp [hi, hin]
  · rw [dif_neg h]
    simp only [Bool.toNat_false, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    rw [if_pos (by omega), if_pos (by omega)]

theorem tapeCount_zero {K : ℕ} (tape : Fin K → Bool) : tapeCount tape 0 = 0 := by
  simp [tapeCount]

/-- Chronological recording reads precisely the mark at the next retained
position. The equality persists on both test and keep histories. -/
theorem advance_marks_eq_tapeCount {F : Type*} {n K d : ℕ}
    (old : SourceCounters n K d) (tape : Fin K → Bool) (r : SourceMarkedReport F)
    (hOld : old.marks.val = tapeCount tape old.keeps.val)
    (hMark : match r with
      | .test _ => True
      | .keep marked _ _ _ => marked = nextTapeMark tape old.keeps.val) :
    (r.advance old).marks.val = tapeCount tape (r.advance old).keeps.val := by
  cases r with
  | test win =>
    change min K (old.marks.val + 0) = tapeCount tape old.keeps.val
    rw [add_zero, hOld, min_eq_right (tapeCount_le _ _)]
  | keep marked family bad expected =>
    change marked = nextTapeMark tape old.keeps.val at hMark
    change min K (old.marks.val + marked.toNat) = tapeCount tape (old.keeps.val + 1)
    rw [hOld, hMark, ← tapeCount_succ, min_eq_right (tapeCount_le _ _)]

/-- At the terminal shortage check, the dummy retained positions record
their unused marks and contribute no additional counted failures. -/
def completeDummyKeeps {n K d : ℕ} (old : SourceCounters n K d) (tape : Fin K → Bool) :
    SourceCounters n K d :=
  { old with marks := ⟨tapeCount tape K, Nat.lt_succ_of_le (tapeCount_le tape K)⟩
             aborted := old.aborted || decide (old.keeps.val < K) }

theorem completeDummyKeeps_marks {n K d : ℕ} (old : SourceCounters n K d) (tape : Fin K → Bool)
    (hOld : old.marks.val = tapeCount tape old.keeps.val) :
    (completeDummyKeeps old tape).marks.val = old.marks.val +
      ∑ i : Fin K, if old.keeps.val ≤ i.val then (tape i).toNat else 0 := by
  change tapeCount tape K = _
  rw [hOld]
  unfold tapeCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos i.isLt]
  by_cases h : i.val < old.keeps.val
  · simp [h, h.not_ge]
  · simp [h, Nat.le_of_not_gt h]

theorem completeDummyKeeps_failure_and_abort {n K d : ℕ} (old : SourceCounters n K d) (tape : Fin K → Bool) :
    (completeDummyKeeps old tape).failures = old.failures ∧
    ((completeDummyKeeps old tape).aborted = true ↔ old.aborted = true ∨ old.keeps.val < K) := by
  simp [completeDummyKeeps]

end QSampVerif.SourceCounters
