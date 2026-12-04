import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPads

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 9200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The original first graph clock for a complete preparation copy. -/
def mbqcOriginalCopyEdgeStart (plans : List MBQCCopyPlan) (i : Fin plans.length) : ℕ :=
  ((mbqcOriginalEdgeSizes plans).take i.val).sum

private theorem sumTake_mono (xs : List ℕ) {a b : ℕ} (h : a ≤ b) : (xs.take a).sum ≤ (xs.take b).sum := by
  have he : (xs.take b).take a = xs.take a := by rw [List.take_take,Nat.min_eq_left h]
  have hs := congrArg List.sum (List.take_append_drop a (xs.take b))
  rw [List.sum_append,he] at hs
  omega

private theorem prefix_succ (plans : List MBQCCopyPlan) (i : Fin plans.length) :
    ((mbqcOriginalEdgeSizes plans).take (i.val+1)).sum = mbqcOriginalCopyEdgeStart plans i +
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length := by
  have hi : i.val < (mbqcOriginalEdgeSizes plans).length := by simp [mbqcOriginalEdgeSizes]
  unfold mbqcOriginalCopyEdgeStart
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton,mbqcOriginalEdgeSizes_at]

/-- Within the actual original copy interval, the public relative and
global graph coordinates identify the same active copy and address. -/
theorem mbqcCopyAtRound_in_interval (sizes : List ℕ) (i : Fin sizes.length) (r : ℕ) (hr : r < sizes[i]) :
    mbqcCopyAtRound sizes ((sizes.take i.val).sum+r) = (i.val,r) := by
  induction sizes with
  | nil => exact Fin.elim0 i
  | cons n ns ih =>
    refine Fin.cases ?_ (fun j => ?_) i hr
    · intro h
      change r < n at h
      simp [mbqcCopyAtRound,h]
    · intro h
      change r < ns[j] at h
      have hStart : ¬ n+(ns.take j.val).sum+r < n := by omega
      have hOffset : n+(ns.take j.val).sum+r-n = (ns.take j.val).sum+r := by omega
      simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,mbqcCopyAtRound,if_neg hStart,hOffset,ih j h]

theorem mbqcOriginalRosterCopyInterval_active (plans : List MBQCCopyPlan) (i : Fin plans.length) (r : ℕ)
    (hr : r < (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length) :
    mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) (mbqcOriginalCopyEdgeStart plans i+r) = (i.val,r) := by
  have hi : i.val < (mbqcOriginalEdgeSizes plans).length := by simp [mbqcOriginalEdgeSizes]
  let j : Fin (mbqcOriginalEdgeSizes plans).length := ⟨i.val,hi⟩
  have h : r < (mbqcOriginalEdgeSizes plans)[j] := by
    change r < (mbqcOriginalEdgeSizes plans)[i.val]
    rwa [mbqcOriginalEdgeSizes_at]
  exact mbqcCopyAtRound_in_interval (mbqcOriginalEdgeSizes plans) j r h

theorem mbqcOriginalRosterCopyInterval_current (plans : List MBQCCopyPlan) (i : Fin plans.length) (r : ℕ)
    (hr : r ≤ (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length) :
    mbqcOriginalCopyProgress plans (mbqcOriginalCopyEdgeStart plans i+r) i = r := by
  unfold mbqcOriginalCopyProgress mbqcOriginalCopyEdgeStart
  rw [Nat.add_sub_cancel_left,Nat.min_eq_right hr]

/-- Every other copy's original plaintext, ciphertext and pad
coordinates are the same throughout the active copy's window. -/
theorem mbqcOriginalRosterCopyInterval_away (plans : List MBQCCopyPlan) (i j : Fin plans.length) (hne : j ≠ i) (r : ℕ)
    (hr : r ≤ (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length) :
    mbqcOriginalCopyProgress plans (mbqcOriginalCopyEdgeStart plans i+r) j =
      mbqcOriginalCopyProgress plans (mbqcOriginalCopyEdgeStart plans i) j := by
  have hd : j.val ≠ i.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hd with h | h
  · have hNext := sumTake_mono (mbqcOriginalEdgeSizes plans) (Nat.succ_le_of_lt h)
    rw [prefix_succ] at hNext
    change mbqcOriginalCopyEdgeStart plans j + _ ≤ mbqcOriginalCopyEdgeStart plans i at hNext
    simp only [mbqcOriginalCopyProgress,mbqcOriginalCopyEdgeStart] at hNext ⊢
    exact (Nat.min_eq_left (by omega)).trans (Nat.min_eq_left (by omega)).symm
  · have hNext := sumTake_mono (mbqcOriginalEdgeSizes plans) (Nat.succ_le_of_lt h)
    rw [prefix_succ] at hNext
    change mbqcOriginalCopyEdgeStart plans i + _ ≤ mbqcOriginalCopyEdgeStart plans j at hNext
    simp only [mbqcOriginalCopyProgress,mbqcOriginalCopyEdgeStart] at hNext ⊢
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.sub_eq_zero_of_le (by omega)]

end QSampVerif
