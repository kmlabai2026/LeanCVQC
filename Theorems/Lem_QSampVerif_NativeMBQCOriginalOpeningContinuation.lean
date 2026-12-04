import Theorems.Lem_QSampVerif_MBQCLiveSuffixReplay
import Theorems.Lem_QSampVerif_NativeMBQCActualHorizontal

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 8300

namespace QSampVerif

open MBQCPadWord NativeFixedTranscript

private abbrev stepResult (B : MBQCCopyReplay) (row col : ℕ) :=
  mbqcHorizontalResult (B.choice.mode row col) (B.horizontalKey row col)
    (B.initial row (col+1)) (B.mask row col) (B.report row col)

/-- The literal prefix decision appends one original horizontal trap
check at the same row and column as the live successor key update. -/
theorem MBQCCopyReplay.liveColumnAccept_succ (B : MBQCCopyReplay) {columns col row : ℕ}
    (hCol : col < columns-1) (hRow : row < B.rows) :
    B.liveColumnAccept columns col (row+1) =
      (B.liveColumnAccept columns col row && (stepResult B row col).2) := by
  let sites := (List.range (columns-1)).flatMap fun c => (List.range B.rows).map fun r => (r,c)
  let valid (p : ℕ × ℕ) := (stepResult B p.1 p.2).2
  let prior (n : ℕ) (p : ℕ × ℕ) := decide (p.2 < col ∨ (p.2 = col ∧ p.1 < n))
  change ((sites.filter (prior (row+1))).all valid) = ((sites.filter (prior row)).all valid && valid (row,col))
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  simp only [List.all_eq_true,List.mem_filter]
  have hCur : (row,col) ∈ sites := by
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_range.mpr hCol,List.mem_map.mpr ⟨row,List.mem_range.mpr hRow,rfl⟩⟩
  constructor
  · intro h
    refine ⟨?_,h (row,col) ⟨hCur,?_⟩⟩
    · intro p hp
      have hOld := of_decide_eq_true hp.2
      exact h p ⟨hp.1,decide_eq_true (by omega)⟩
    · exact decide_eq_true (Or.inr ⟨rfl,Nat.lt_succ_self _⟩)
  · rintro ⟨h,hHere⟩ p hp
    have hp' := of_decide_eq_true hp.2
    by_cases hEarlier : p.2 < col ∨ (p.2 = col ∧ p.1 < row)
    · exact h p ⟨hp.1,decide_eq_true hEarlier⟩
    · have he : p = (row,col) := Prod.ext (by omega) (by omega)
      rw [he]
      exact hHere

/-- Once the original opening's successor key has been fixed, the old
endpoint keys and measured pad can be forgotten by the copy controller.
The future command and the original terminal downgraded key depend on
the same surviving original state in both replays. -/
theorem MBQCCopyReplay.afterHorizontal_sameSuccessor (B C : MBQCCopyReplay)
    (hRows : B.rows = C.rows) (hMode : B.choice = C.choice) (columns col row : ℕ)
    (hCol : col < columns-1) (hRow : row < B.rows)
    (hLive : ∀ r ≠ row, B.liveColumnKey col row r = C.liveColumnKey col row r)
    (hPrefix : B.liveColumnAccept columns col row = C.liveColumnAccept columns col row)
    (hResult : stepResult B row col = stepResult C row col)
    (hInitial : ∀ r c, col < c → B.initial r c = C.initial r c)
    (hMask : ∀ r c, col < c ∨ (col = c ∧ row+1 ≤ r) → B.mask r c = C.mask r c)
    (hReport : ∀ r c, col < c ∨ (col = c ∧ row+1 ≤ r) → B.report r c = C.report r c) :
    (∀ r ≥ row+1, B.horizontalMessage r col = C.horizontalMessage r col) ∧
      (∀ c > col, ∀ r, B.horizontalMessage r c = C.horizontalMessage r c) ∧
      (∀ r, B.outputKey columns r = C.outputKey columns r) ∧ B.accepts columns = C.accepts columns := by
  have hKeys : ∀ r, B.liveColumnKey col (row+1) r = C.liveColumnKey col (row+1) r := by
    intro r
    rw [B.liveColumnKey_succ,C.liveColumnKey_succ]
    have hNew := congrArg Prod.fst hResult
    change Function.update (B.liveColumnKey col row) row (stepResult B row col).1 r =
      Function.update (C.liveColumnKey col row) row (stepResult C row col).1 r
    rw [hNew]
    by_cases hr : r = row
    · subst r
      simp only [Function.update_self]
    · rw [Function.update_of_ne hr,Function.update_of_ne hr,hLive r hr]
  have hChecked : B.liveColumnAccept columns col (row+1) = C.liveColumnAccept columns col (row+1) := by
    rw [B.liveColumnAccept_succ hCol hRow,C.liveColumnAccept_succ hCol (hRows ▸ hRow),hPrefix,hResult]
  have hLater := B.liveColumn_future_congr C hRows hMode col (row+1) hKeys hInitial hMask hReport
  have hAccept := B.liveColumn_accepts_congr C hRows hMode columns col (row+1)
  exact ⟨fun r hr => (hLater.1 r hr).1,fun c hc r => (hLater.2.1 c hc r).1,hLater.2.2 columns hCol,
    hAccept hKeys hChecked hInitial hMask hReport⟩

end QSampVerif
