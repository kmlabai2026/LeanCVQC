import Theorems.Lem_QSampVerif_NativeMBQCOriginalRealClear
import Theorems.Lem_QSampVerif_MBQCRealPauliChronology

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCRealTrajectory
open TrapCopy
open scoped Matrix Classical

noncomputable section

private abbrev RowLabels (rows cols : ℕ) := Fin rows → Fin cols → Bool

/-- The logical real-copy action of one original edge, with the exact
isolated measured Pauli and copied decoded readout at horizontal edges. -/
def mbqcOriginalRealLogicalEdge {rows cols : ℕ} (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : RowLabels rows cols) (u : QState rows) : BrickworkEdge → QState rows
  | .vertical r c => if h : (.vertical r c : BrickworkEdge).inGrid rows cols then
      fun x => if x ⟨r,h.1⟩ && x ⟨r+1,h.2.2.1⟩ then -u x else u x else u
  | .horizontal r c => if h : (.horizontal r c : BrickworkEdge).inGrid rows cols then
      realPauliRowResponse (angle r c) (flip ⟨r,h.1⟩ ⟨c,h.2.1⟩) (sign ⟨r,h.1⟩ ⟨c,h.2.1⟩)
        (decoded ⟨r,h.1⟩ ⟨c,h.2.1⟩) ⟨r,h.1⟩ u else u

/-- The length-`k` logical prefix visits exactly the original edge list. -/
def mbqcOriginalRealLogicalPrefix {rows cols : ℕ} (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : RowLabels rows cols) (u : QState rows) (k : ℕ) : QState rows :=
  ((brickworkEdges rows cols).take k).foldl (mbqcOriginalRealLogicalEdge angle flip sign decoded) u

private theorem realLogicalPrefix_succ {rows cols k : ℕ} {e : BrickworkEdge}
    (h : (brickworkEdges rows cols)[k]? = some e) (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : RowLabels rows cols) (u : QState rows) :
    mbqcOriginalRealLogicalPrefix angle flip sign decoded u (k+1) =
      mbqcOriginalRealLogicalEdge angle flip sign decoded (mbqcOriginalRealLogicalPrefix angle flip sign decoded u k) e := by
  obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp h
  simp only [mbqcOriginalRealLogicalPrefix,List.take_succ_eq_append_getElem hk,he,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- At each physical copy cut the original plaintext state realizes the
next edge of the logical prefix with the same raw Pauli and decoder bits. -/
theorem mbqcOriginalRealLive_next_of_trace {rows cols k : ℕ} (hc : 0 < cols)
    (hk : k < (brickworkEdges rows cols).length) (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : RowLabels rows cols) (u : QState rows)
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) ×
      NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (hHorizontal : ∀ (r c : ℕ) (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)),
      let p := mbqcOriginalHorizontalLeft h
      let w := mbqcOriginalCopyHorizontalWord h
      flip p.val.1 p.val.2 = nativeMBQCMeasuredBit (w q.1) ∧
      sign p.val.1 p.val.2 = nativeMBQCMeasuredBit (w q.2) ∧
      decoded p.val.1 p.val.2 = nativeMBQCMeasuredBit (w d)) :
    mbqcOriginalCopyPlainAdvance rows cols Unit (fun a b => .real (angle a b)) k
      (mbqcOriginalRealLive hc (mbqcOriginalRealLogicalPrefix angle flip sign decoded u k)) q d =
        mbqcOriginalRealLive hc (mbqcOriginalRealLogicalPrefix angle flip sign decoded u (k+1)) := by
  let e := (brickworkEdges rows cols)[k]
  have hEdge : (brickworkEdges rows cols)[k]? = some e := List.getElem?_eq_getElem hk
  cases he : e with
  | vertical r c =>
    have h := hEdge.trans (congrArg some he)
    have hIn := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
    rw [realLogicalPrefix_succ h,mbqcOriginalRealLogicalEdge,dif_pos hIn]
    exact mbqcOriginalRealLive_vertical h hc angle _ q d
  | horizontal r c =>
    have h := hEdge.trans (congrArg some he)
    have hIn := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
    obtain ⟨hf,hs,hd⟩ := hHorizontal r c h
    rw [realLogicalPrefix_succ h,mbqcOriginalRealLogicalEdge,dif_pos hIn]
    change _ = mbqcOriginalRealLive hc (realPauliRowResponse (angle r c)
      (flip (mbqcOriginalHorizontalLeft h).val.1 (mbqcOriginalHorizontalLeft h).val.2)
      (sign (mbqcOriginalHorizontalLeft h).val.1 (mbqcOriginalHorizontalLeft h).val.2)
      (decoded (mbqcOriginalHorizontalLeft h).val.1 (mbqcOriginalHorizontalLeft h).val.2)
      (mbqcOriginalHorizontalLeft h).val.1 _)
    rw [hf,hs,hd]
    exact mbqcOriginalRealLive_horizontal h hc angle _ q d

private theorem finRange_values (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem column_verticalMatrix {rows cols : ℕ} (hr : 2 ≤ rows) (c : Fin cols) (u : QState rows) :
    MBQCRealColumn.vertical c u = verticalMatrix hr c.val *ᵥ u := by
  cases h : verticalMode c.val with
  | none =>
    have hColumn (r : ℕ) : brickworkVertical r c.val = false := by simpa only [h] using verticalMode_spec c.val r
    rw [MBQCRealColumn.vertical_eq_identity c hColumn,verticalMatrix,h,Matrix.one_mulVec]
  | some b =>
    have hColumn (r : ℕ) : brickworkVertical r c.val = decide (r % 2 = b.toNat) := by
      simpa only [h] using verticalMode_spec c.val r
    rw [MBQCRealColumn.vertical_eq_matching hr b c hColumn,verticalMatrix,h]

private theorem realLogicalColumn {rows cols : ℕ} (hr : 2 ≤ rows) (c : Fin cols) (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : RowLabels rows cols) (u : QState rows) :
    (brickworkColumnEdges rows cols c.val).foldl (mbqcOriginalRealLogicalEdge angle flip sign decoded) u =
      pauliRecordedColumn hr angle flip sign decoded c u := by
  unfold brickworkColumnEdges pauliRecordedColumn
  have hV : (((List.range (rows-1)).filter fun r => brickworkVertical r c.val).map
      fun r => BrickworkEdge.vertical r c.val).foldl (mbqcOriginalRealLogicalEdge angle flip sign decoded) u =
      MBQCRealColumn.vertical c u := by
    rw [← Column.pairs_values rows c.val,List.map_map,List.foldl_map]
    unfold MBQCRealColumn.vertical
    congr 1
    funext state p
    have hp : (BrickworkEdge.vertical p.val c.val).inGrid rows cols :=
      ⟨Nat.lt_of_succ_lt p.property.1,c.isLt,p.property.1,c.isLt⟩
    simp only [Function.comp_def,mbqcOriginalRealLogicalEdge,dif_pos hp,MBQCRealColumn.verticalRow]
    funext x
    exact (mbqcVerticalRound_run (VerticalSweep.upper p) (VerticalSweep.lower p) _ state x).symm
  rw [List.foldl_append,hV,column_verticalMatrix hr]
  by_cases hc : c.val+1 < cols
  · rw [if_pos hc,if_pos hc,← finRange_values rows,List.map_map,List.foldl_map]
    congr 1
    funext state r
    have hf : (BrickworkEdge.horizontal r.val c.val).inGrid rows cols := ⟨r.isLt,c.isLt,r.isLt,hc⟩
    simp only [Function.comp_def,mbqcOriginalRealLogicalEdge,dif_pos hf]
  · simp only [if_neg hc,List.foldl_nil]

/-- The entire original physical edge order implements the recorded
logical brickwork columns, including the final unmeasured column. -/
theorem mbqcOriginalRealLogicalPrefix_final {rows cols : ℕ} (hr : 2 ≤ rows)
    (angle : ℕ → ℕ → ZMod 8) (flip sign decoded : RowLabels rows cols) (u : QState rows) :
    mbqcOriginalRealLogicalPrefix angle flip sign decoded u (brickworkEdges rows cols).length =
      (List.finRange cols).foldl (fun v c => pauliRecordedColumn hr angle flip sign decoded c v) u := by
  rw [mbqcOriginalRealLogicalPrefix,List.take_length,brickworkEdges,← finRange_values cols,List.foldl_flatMap,List.foldl_map]
  congr 1
  funext v c
  exact realLogicalColumn hr c angle flip sign decoded v

/-- A complete physical real-copy history with no measured X faults
keeps the original compiled logical output at each full decoded record,
up to its exact branch scalar. -/
theorem mbqcOriginalRealLogicalPrefix_noFlip {rows cols : ℕ} (hr : 2 ≤ rows)
    (angle : ℕ → ℕ → ZMod 8) (sign decoded : RowLabels rows cols) (u : QState rows) :
    mbqcOriginalRealLogicalPrefix angle (fun _ _ => false) sign decoded u (brickworkEdges rows cols).length =
      ((List.finRange cols).map (pauliRecordedColumnScalar (fun _ _ => false) sign decoded)).prod •
        logicalOutput hr angle cols u := by
  rw [mbqcOriginalRealLogicalPrefix_final hr,pauliRecordedSweep_noFlip]

end

end QSampVerif
