import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement
import Theorems.Lem_QSampVerif_RSPFixedWindowTags

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The live source chart grows precisely at the actual retained calls
in the original attempt order. Tests and surplus preparations use the
same current chart. -/
def nativeSourceAttemptRank (windows : RSPKeepWindows) (i : ℕ) : ℕ :=
  ((windows.tagged.take i).filter Prod.snd).length

theorem nativeSourceAttemptRank_zero (windows : RSPKeepWindows) : nativeSourceAttemptRank windows 0 = 0 := rfl

theorem nativeSourceAttemptRank_succ (windows : RSPKeepWindows) (i : Fin windows.tagged.length) :
    nativeSourceAttemptRank windows (i.val+1) = nativeSourceAttemptRank windows i.val + (windows.tagged.get i).2.toNat := by
  rw [nativeSourceAttemptRank,List.take_succ_eq_append_getElem i.isLt,List.filter_append,List.length_append]
  change _ + ([windows.tagged.get i].filter Prod.snd).length = _
  cases h : (windows.tagged.get i).2 <;> simp [nativeSourceAttemptRank,List.get_eq_getElem] at h ⊢ <;> simp [h]

theorem nativeSourceAttemptRank_le (windows : RSPKeepWindows) (i : ℕ) :
    nativeSourceAttemptRank windows i ≤ windows.before.length := by
  have hLength : (windows.tagged.filter Prod.snd).length = windows.before.length := by
    have h := congrArg List.length windows.tagged_retained
    simpa only [List.length_map] using h
  rw [← hLength]
  exact ((List.take_sublist i windows.tagged).filter Prod.snd).length_le

theorem nativeSourceAttemptRank_final (windows : RSPKeepWindows) :
    nativeSourceAttemptRank windows windows.tagged.length = windows.before.length := by
  unfold nativeSourceAttemptRank
  rw [List.take_length]
  have h := congrArg List.length windows.tagged_retained
  simpa only [List.length_map] using h

theorem nativeSourceAttemptRank_literal_succ (choose : ℕ → Bool) (K N : ℕ)
    (i : Fin N) :
    let windows := rspSourceKeepWindows choose K N
    nativeSourceAttemptRank windows (i.val+1) = nativeSourceAttemptRank windows i.val +
      (decide (i.val ∈ rspKeptIndices choose K N)).toNat := by
  intro windows
  have hTags := rspSourceKeepWindows_tagged choose K N
  have hLength : windows.tagged.length = N := by simp only [windows,hTags,List.length_map,List.length_range]
  let j : Fin windows.tagged.length := Fin.cast hLength.symm i
  have hRank := nativeSourceAttemptRank_succ windows j
  have hRead : (windows.tagged.get j).2 = decide (i.val ∈ rspKeptIndices choose K N) := by
    change (windows.tagged[j.val]'j.isLt).2 = _
    simp only [windows,hTags,List.getElem_map,List.getElem_range,j,Fin.val_cast]
  rw [hRead] at hRank
  exact hRank

end QSampVerif.HNTest.NativeLabel
