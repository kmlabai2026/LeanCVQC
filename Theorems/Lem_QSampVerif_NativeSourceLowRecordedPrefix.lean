import Theorems.Lem_QSampVerif_NativeSourceLowWindowRecords
import Theorems.Lem_QSampVerif_NativeSourceRecordedHistory

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

theorem nativeSourceOriginalRawWindowPath_preservesPrefix (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (window : List ℕ) (h : List NativeSourcePublicRecord)
    (raw : NativeSourceRawWindow (fun i => NativeUnretainedAttemptRecord S κ L
      (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true)) window) :
    h <+: (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window h raw).1 := by
  induction window generalizing h with
  | nil => exact List.prefix_refl _
  | cons i tail ih =>
    obtain ⟨u,v⟩ := raw
    let step := nativeSourceOriginalRawWindowStep P S κ L k decode request
    have hStep : h <+: (step i h u).1 := by
      exact ⟨_,rfl⟩
    exact hStep.trans (ih (step i h u).1 v)

private theorem nativeSourceRecordedHistory_preservesPrefix {N : ℕ} {A : Fin N → Type*} {R : Type*}
    (join : ∀ i, A i → List R → List R) (hJoin : ∀ i (a : A i) h, h <+: join i a h)
    (raw : ∀ i, A i) (init : List R) {m k : ℕ} (hle : m ≤ k) :
    nativeSourceRecordedHistory join raw init m <+: nativeSourceRecordedHistory join raw init k := by
  induction hle with
  | refl => exact List.prefix_refl _
  | step hm ih =>
    apply ih.trans
    rw [nativeSourceRecordedHistory]
    split
    · exact hJoin _ _ _
    · exact List.prefix_refl _

/-- Carry the exact original attempt index and record through a
chronological window telescope. The row certificate may retain the
actual private axes and label of the local physical branch. -/
theorem nativeSourceRecordedHistory_windowShape {B : Type*} (windows : RSPKeepWindows)
    {R : Fin windows.before.length → Type*}
    (before after : ∀ i, R i → List B → List B) (goodRow : ∀ i, R i → List B → B → Prop)
    (hPrefix : ∀ i (u : R i) h, h <+: before i u h)
    (hLength : ∀ i (u : R i) h, (before i u h).length = h.length + (windows.before.get i).1.length)
    (hAfter : ∀ i (u : R i) h, ∃ row, after i u h = before i u h ++ [row] ∧ goodRow i u h row)
    (raw : ∀ i, R i) (i : Fin windows.before.length) :
    let N := windows.before.length
    let history := nativeSourceRecordedHistory after raw []
    let pre := before i (raw i) (history i.val)
    (history N).length = (windows.before.flatMap (fun w => w.1 ++ [w.2])).length ∧
    pre.length = ((windows.before.take i.val).flatMap (fun w => w.1 ++ [w.2])).length + (windows.before.get i).1.length ∧
    ∃ row, (pre ++ [row]) <+: history N ∧ goodRow i (raw i) (history i.val) row := by
  intro N history pre
  have hJoin (j : Fin N) u h : h <+: after j u h := by
    obtain ⟨row,hq,_⟩ := hAfter j u h
    rw [hq]
    exact (hPrefix j u h).trans ⟨[row],rfl⟩
  have hLen (k : ℕ) (hk : k ≤ N) :
      (history k).length = ((windows.before.take k).flatMap (fun w => w.1 ++ [w.2])).length := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let j : Fin N := ⟨k,hk⟩
      obtain ⟨row,hq,_⟩ := hAfter j (raw j) (history k)
      rw [show history (k+1) = after j (raw j) (history k) from nativeSourceRecordedHistory_succ _ _ _ j,
        hq,List.length_append,List.length_singleton,hLength,ih (Nat.le_of_succ_le hk),
        List.take_succ_eq_append_getElem j.isLt,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.length_append,List.length_append,List.length_singleton]
      exact Nat.add_assoc _ _ _
  obtain ⟨row,hq,hGood⟩ := hAfter i (raw i) (history i.val)
  refine ⟨?_,(hLength i (raw i) (history i.val)).trans
    (congrArg (· + (windows.before.get i).1.length) (hLen i.val i.isLt.le)),row,?_,hGood⟩
  · rw [hLen N le_rfl,List.take_length]
  · have hNext := nativeSourceRecordedHistory_succ after raw [] i
    change history (i.val+1) = after i (raw i) (history i.val) at hNext
    rw [← hq,← hNext]
    exact nativeSourceRecordedHistory_preservesPrefix _ hJoin raw [] i.isLt

end QSampVerif.HNTest.NativeLabel
