import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts
import Theorems.Lem_QSampVerif_MBQCCopyRoundIndex
import Theorems.Lem_QSampVerif_NativeMBQCOriginalLiveVertex

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The original edge dispatcher uses this exact list of copy sizes. -/
abbrev mbqcOriginalEdgeSizes (plans : List MBQCCopyPlan) : List ℕ :=
  (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds

private theorem mbqcOriginalEdgeSizes_length (plans : List MBQCCopyPlan) :
    (mbqcOriginalEdgeSizes plans).length = plans.length := by
  simp [mbqcOriginalEdgeSizes]

private theorem mbqcOriginalEdgeSizes_at (plans : List MBQCCopyPlan) (j : Fin plans.length) :
    (mbqcOriginalEdgeSizes plans)[j.val]'(by rw [mbqcOriginalEdgeSizes_length]; exact j.isLt) =
      (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length := by
  simp only [mbqcOriginalEdgeSizes,List.getElem_map]
  rfl

/-- The addressed original copy at a literal global edge clock. -/
noncomputable def mbqcOriginalEdgeCopy (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    Fin plans.length :=
  let sizes := mbqcOriginalEdgeSizes plans
  ⟨(mbqcCopyAtRound sizes k).1,by
    obtain ⟨j,hj,_⟩ := mbqcCopyAtRound_within (sizes := sizes) hk
    rw [hj,← mbqcOriginalEdgeSizes_length]
    exact j.isLt⟩

/-- The clamped local edge clock at an original global cut. This also
describes the terminal rounds, when every copy remains fully live at
its final column and no edge is consumed. -/
def mbqcOriginalCopyProgress (plans : List MBQCCopyPlan) (k : ℕ) (j : Fin plans.length) : ℕ :=
  min (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length
    (k-((mbqcOriginalEdgeSizes plans).take j.val).sum)

private theorem sumTake_mono (xs : List ℕ) {a b : ℕ} (h : a ≤ b) : (xs.take a).sum ≤ (xs.take b).sum := by
  have he : (xs.take b).take a = xs.take a := by rw [List.take_take,Nat.min_eq_left h]
  have hs := congrArg List.sum (List.take_append_drop a (xs.take b))
  rw [List.sum_append,he] at hs
  omega

private theorem sumTake_next (xs : List ℕ) {a : ℕ} (ha : a < xs.length) :
    ((xs.take (a+1)).sum) = (xs.take a).sum + xs[a] := by
  rw [List.take_succ_eq_append_getElem ha,List.sum_append,List.sum_singleton]

private theorem originalEdgeCopy_at (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    let j := mbqcOriginalEdgeCopy plans hk
    let s := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    s < (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length := by
  intro j s
  obtain ⟨i,hi,hR⟩ := mbqcCopyAtRound_within (sizes := mbqcOriginalEdgeSizes plans) hk
  have he : i.val = j.val := hi.symm
  have hj : j.val < (mbqcOriginalEdgeSizes plans).length := by rw [mbqcOriginalEdgeSizes_length]; exact j.isLt
  let j' : Fin (mbqcOriginalEdgeSizes plans).length := ⟨j.val,hj⟩
  have hJ : i = j' := Fin.ext he
  have hBound : s < (mbqcOriginalEdgeSizes plans)[j.val]'hj := by
    change s < (mbqcOriginalEdgeSizes plans)[j']
    exact hJ ▸ hR
  rwa [mbqcOriginalEdgeSizes_at plans j] at hBound

/-- The local copy clock and its successor are the exact original
dispatcher offset and its successor. -/
theorem mbqcOriginalCopyProgress_current (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    let j := mbqcOriginalEdgeCopy plans hk
    let s := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    mbqcOriginalCopyProgress plans k j = s ∧ mbqcOriginalCopyProgress plans (k+1) j = s+1 := by
  intro j s
  let sizes := mbqcOriginalEdgeSizes plans
  have hr : s = k-(sizes.take j.val).sum := mbqcCopyAtRound_offset sizes k
  have hStart : (sizes.take j.val).sum ≤ k := mbqcCopyAtRound_prefix_le sizes k
  have hEnd := originalEdgeCopy_at plans hk
  unfold mbqcOriginalCopyProgress
  have hNext : k+1-(sizes.take j.val).sum = s+1 := by omega
  rw [← hr,hNext,Nat.min_eq_right hEnd.le,Nat.min_eq_right (Nat.succ_le_of_lt hEnd)]
  exact ⟨rfl,rfl⟩

/-- An edge touches only its original addressed copy. Every earlier
last column, later graph input, and other resource stays at the same cut. -/
theorem mbqcOriginalCopyProgress_away (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans)
    (j : Fin plans.length) (hj : j ≠ mbqcOriginalEdgeCopy plans hk) :
    mbqcOriginalCopyProgress plans (k+1) j = mbqcOriginalCopyProgress plans k j := by
  let sizes := mbqcOriginalEdgeSizes plans
  let i := mbqcOriginalEdgeCopy plans hk
  let s := (mbqcCopyAtRound sizes k).2
  have hStart : (sizes.take i.val).sum ≤ k := mbqcCopyAtRound_prefix_le sizes k
  have hOff : s = k-(sizes.take i.val).sum := mbqcCopyAtRound_offset sizes k
  have hEnd : s < (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length := originalEdgeCopy_at plans hk
  have μ : j.val ≠ i.val := fun e => hj (Fin.ext e)
  unfold mbqcOriginalCopyProgress
  rcases lt_or_gt_of_ne μ with hl | hg
  · have hInter := (sumTake_mono sizes (Nat.succ_le_of_lt hl)).trans hStart
    have hj' : j.val < sizes.length := by rw [mbqcOriginalEdgeSizes_length]; exact j.isLt
    rw [sumTake_next sizes hj',mbqcOriginalEdgeSizes_at plans j] at hInter
    change min _ (k+1-(sizes.take j.val).sum) = min _ (k-(sizes.take j.val).sum)
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
  · have hInter := sumTake_mono sizes (Nat.succ_le_of_lt hg)
    have hi' : i.val < sizes.length := by rw [mbqcOriginalEdgeSizes_length]; exact i.isLt
    rw [sumTake_next sizes hi',mbqcOriginalEdgeSizes_at plans i] at hInter
    change min _ (k+1-(sizes.take j.val).sum) = min _ (k-(sizes.take j.val).sum)
    rw [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ (sizes.take j.val).sum),
      Nat.sub_eq_zero_of_le (by omega : k ≤ (sizes.take j.val).sum)]

/-- All copies retain their original last-column coordinates after the
whole edge sweep, throughout every terminal conversion. -/
theorem mbqcOriginalCopyProgress_terminal (plans : List MBQCCopyPlan) {k : ℕ} (hk : mbqcPlanEdgeRounds plans ≤ k)
    (j : Fin plans.length) :
    mbqcOriginalCopyProgress plans k j = (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length := by
  let sizes := mbqcOriginalEdgeSizes plans
  have hJ : j.val < sizes.length := by rw [mbqcOriginalEdgeSizes_length]; exact j.isLt
  have ht := sumTake_mono sizes (show j.val+1 ≤ sizes.length from hJ)
  rw [List.take_length,sumTake_next sizes hJ,mbqcOriginalEdgeSizes_at plans j] at ht
  have hSum : sizes.sum ≤ k := hk
  unfold mbqcOriginalCopyProgress
  exact Nat.min_eq_left (by change _ ≤ k-(sizes.take j.val).sum; omega)

end QSampVerif
