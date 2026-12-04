import Theorems.Lem_QSampVerif_NativeSourceWindowClockPositions
import Theorems.Lem_QSampVerif_NativeSourceLabelChronology

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Local replay proved at each original clock slot suffices for all
intervening, retained, and trailing pieces of the source windows. -/
theorem nativeSourceWindowClockIntertwine {A B : ℕ → Type*}
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℝ (A k)] [∀ k, AddCommGroup (B k)] [∀ k, Module ℝ (B k)]
    (keep : ℕ → Bool) (K N : ℕ) (x : A 0) (read : ∀ k, A k →ₗ[ℝ] B k) :
    let W := rspSourceKeepWindows keep K N
    let rank := nativeSourceAttemptRank W
    ∀ (unretained : ∀ k, ℕ → A k →ₗ[ℝ] A k) (retained : ∀ k, ℕ → A k →ₗ[ℝ] A (k+1))
      (clock : ∀ i : Fin W.tagged.length, B (rank i.val) →ₗ[ℝ] B (rank (i.val+1))),
      let U (k j : ℕ) := nativeSourceClockChannel (V := B) W clock j k k
      let R (k j : ℕ) := nativeSourceClockChannel (V := B) W clock j k (k+1)
      (∀ i : Fin W.tagged.length, (W.tagged.get i).2 = false →
        ∀ y, read (rank i.val) (unretained (rank i.val) i.val y) = U (rank i.val) i.val (read (rank i.val) y)) →
      (∀ i : Fin W.tagged.length, (W.tagged.get i).2 = true →
        ∀ y, read (rank i.val+1) (retained (rank i.val) i.val y) = R (rank i.val) i.val (read (rank i.val) y)) →
      let count := W.before.length
      read count (nativeAttemptWindow (unretained count) W.after
        (dependentChronologicalApply A x count (fun i =>
          (retained i.val (W.before.get i).2).comp (nativeAttemptWindow (unretained i.val) (W.before.get i).1)))) =
        nativeAttemptWindow (U count) W.after
          (dependentChronologicalApply B (read 0 x) count (fun i =>
            (R i.val (W.before.get i).2).comp (nativeAttemptWindow (U i.val) (W.before.get i).1))) := by
  intro W rank unretained retained clock U R hStationary hGrowing count
  let Same (k j : ℕ) := ∀ y : A k, read k (unretained k j y) = U k j (read k y)
  let More (k j : ℕ) := ∀ y : A k, read (k+1) (retained k j y) = R k j (read k y)
  have hSame (k j : ℕ) (h : (∃ p : Fin count, p.val = k ∧ j ∈ (W.before.get p).1) ∨
      (k = count ∧ j ∈ W.after)) : Same k j := by
    obtain ⟨hj,hFlag,hRank,_⟩ := nativeSourceClockPosition_unretained keep K N k j h
    have hAt : Same (rank j) j := hStationary ⟨j,hj⟩ hFlag
    exact Eq.mp (congrArg (fun k => Same k j) hRank) hAt
  have hMore (k : Fin count) : More k.val (W.before.get k).2 := by
    let j := (W.before.get k).2
    obtain ⟨hj,hFlag,hRank,_⟩ := nativeSourceClockPosition_retained keep K N k
    have hAt : More (rank j) j := hGrowing ⟨j,hj⟩ hFlag
    exact Eq.mp (congrArg (fun k => More k j) hRank) hAt
  exact nativeSourceWindowIntertwine_onWindows W x read (read 0 x) rfl unretained U
    (fun i => retained i.val (W.before.get i).2) (fun i => R i.val (W.before.get i).2)
    (fun i j h => hSame i.val j (.inl ⟨i,rfl,h⟩)) (fun j h => hSame count j (.inr ⟨rfl,h⟩)) hMore

end QSampVerif.HNTest.NativeLabel
