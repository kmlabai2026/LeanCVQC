import Theorems.Lem_QSampVerif_NativeSourceLowWindowRecords
import Theorems.Lem_QSampVerif_NativeSourceProtectedLog
import Theorems.Lem_QSampVerif_RSPHonestTagPlacement

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement

/-- The graph rank reads the actual retained attempt of the original
fixed native schedule, with its request axes and recovered private label. -/
theorem nativeSourceGroupedLog_keptRow_of_windows {r : ℕ} [NeZero r]
    (request : ℕ → RSPAttemptRequest) (history : List NativeSourcePublicRecord) (windows : RSPKeepWindows)
    (hLen : windows.before.length = r*r)
    (hWindows : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares request) (r*r) history.length)
    (hKeep : r*r ≤ (nativeSourceGroupedLog (r*r) request history).retained.length) (v : RSPTagVertex r) :
    let rank := Fin.cast hLen.symm (rspTagVertexOrder r v)
    let i := (windows.before.get rank).2
    keptAtTagVertex r (nativeSourceGroupedLog (r*r) request history) hKeep v =
      ⟨i,sourceRequestAxes (request i),(history.getD i ([],[],fun _ => false)).2.2⟩ := by
  intro rank i
  let read (j : ℕ) : RSPRetainedPreparation :=
    ⟨j,sourceRequestAxes (request j),(history.getD j ([],[],fun _ => false)).2.2⟩
  let log := nativeSourceGroupedLog (r*r) request history
  have hRows : log.retained.reverse = windows.before.map (read ∘ Prod.snd) := by
    unfold log
    rw [nativeSourceGroupedLog_eq_protected]
    simp only [nativeSourceProtectedLog,List.reverse_reverse,← hWindows,List.map_map,read,Function.comp_def]
  have hAt := congrArg (fun rows : List RSPRetainedPreparation => rows.getD rank.val (read i)) hRows
  have hLeft : rank.val < log.retained.reverse.length := by rw [hRows,List.length_map]; exact rank.isLt
  have hRight : rank.val < (windows.before.map (read ∘ Prod.snd)).length := by simpa only [List.length_map] using rank.isLt
  rw [List.getD_eq_getElem _ _ hLeft,List.getD_eq_getElem _ _ hRight,List.getElem_map] at hAt
  exact hAt

/-- In a schedule that flattens to the actual consecutive attempts,
the retained attempt's index is the size of its entire preceding block. -/
theorem rspKeepWindows_before_index (windows : RSPKeepWindows) (attempts : ℕ)
    (hOrder : windows.flatten = List.range attempts) (i : Fin windows.before.length) :
    let pre := (windows.before.take i.val).flatMap (fun w => w.1 ++ [w.2])
    (windows.before.get i).2 = pre.length + (windows.before.get i).1.length := by
  intro pre
  let w := windows.before.get i
  let rest := (windows.before.drop (i.val+1)).flatMap (fun w => w.1 ++ [w.2]) ++ windows.after
  have hSplit : windows.before = windows.before.take i.val ++ w :: windows.before.drop (i.val+1) := by
    have h := List.take_append_drop i.val windows.before
    rw [List.drop_eq_getElem_cons i.isLt] at h
    exact h.symm
  have hRange : ((pre ++ w.1) ++ w.2 :: rest) = List.range attempts := by
    rw [← hOrder]
    unfold RSPKeepWindows.flatten
    rw [hSplit,List.flatMap_append,List.flatMap_cons]
    simp only [List.append_assoc,List.cons_append,List.nil_append,pre,w,rest]
  have hLength : (pre ++ w.1).length < (List.range attempts).length := by rw [← hRange]; simp
  have hAt := congrArg (fun xs : List ℕ => xs.getD (pre ++ w.1).length 0) hRange
  have hValue : ((pre ++ w.1) ++ w.2 :: rest).getD (pre ++ w.1).length 0 = w.2 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [hValue,List.getD_eq_getElem _ _ hLength,List.getElem_range,List.length_append] at hAt
  exact hAt

/-- A retained raw row found at its exact chronological offset supplies
the original graph vertex with that row's actual label bits. -/
theorem nativeSourceGroupedLog_keptRow_fromPrefix {r : ℕ} [NeZero r]
    (request : ℕ → RSPAttemptRequest) (history : List NativeSourcePublicRecord) (windows : RSPKeepWindows)
    (hLen : windows.before.length = r*r)
    (hWindows : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares request) (r*r) history.length)
    (hKeep : r*r ≤ (nativeSourceGroupedLog (r*r) request history).retained.length)
    (v : RSPTagVertex r) (pre : List NativeSourcePublicRecord) (row : NativeSourcePublicRecord)
    (hPre : pre ++ [row] <+: history) (hIndex : pre.length = (windows.before.get (Fin.cast hLen.symm (rspTagVertexOrder r v))).2) :
    let i := (windows.before.get (Fin.cast hLen.symm (rspTagVertexOrder r v))).2
    keptAtTagVertex r (nativeSourceGroupedLog (r*r) request history) hKeep v =
      ⟨i,sourceRequestAxes (request i),row.2.2⟩ := by
  intro i
  rw [nativeSourceGroupedLog_keptRow_of_windows request history windows hLen hWindows hKeep v]
  change pre.length = i at hIndex
  have hAt : history.getD i ([],[],fun _ => false) = row := by
    obtain ⟨tail,hTail⟩ := hPre
    rw [← hIndex,← hTail,List.append_assoc,List.singleton_append,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [hAt]

end QSampVerif.HNTest.NativeLabel
