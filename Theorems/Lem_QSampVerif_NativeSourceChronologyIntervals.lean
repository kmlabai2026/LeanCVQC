import Theorems.Lem_QSampVerif_NativeSourceRealWindowPaths
import Theorems.Lem_QSampVerif_NativeSourceTapeOriginalSchedule

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- Splitting the chronological tape at an original response preserves
the exact width at that cut. The suffix carries the changed live chart
of each subsequent operation. -/
theorem dependentChronologicalApply_add {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] (a b : ℕ) (x : V 0)
    (T : ∀ i : Fin (a+b), V i.val →ₗ[ℝ] V (i.val+1)) :
    dependentChronologicalApply V x (a+b) T =
      dependentChronologicalApply (fun i => V (a+i))
        (dependentChronologicalApply V x a (fun i => T ⟨i.val,by have := i.isLt; omega⟩)) b
        (fun i => T ⟨a+i.val,by have := i.isLt; omega⟩) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change dependentChronologicalApply V x (a+b+1) T = _
    rw [dependentChronologicalApply_succ,dependentChronologicalApply_succ]
    exact congrArg (fun y => T (Fin.last (a+b)) y) (ih fun i => T i.castSucc)

/-- No retained position occurs in the unretained portion of a fixed
window. Each original attempt there uses that window's input rank. -/
theorem nativeSourceAttemptRank_inBefore (choose : ℕ → Bool) (K N : ℕ)
    (k : Fin (rspSourceKeepWindows choose K N).before.length)
    (j : Fin ((rspSourceKeepWindows choose K N).before.get k).1.length) :
    let windows := rspSourceKeepWindows choose K N
    let row := windows.before.get k
    let i := row.1.get j
    nativeSourceAttemptRank windows i = k.val ∧ i < N ∧ windows.tagged[i]? = some (i,false) := by
  intro windows row i
  let emit (w : List ℕ × ℕ) := w.1.map (fun i => (i,false)) ++ [(w.2,true)]
  let beforeRows := (windows.before.take k.val).flatMap emit
  let left := (row.1.take j.val).map (fun i => (i,false))
  let prior := beforeRows ++ left
  let right := (row.1.drop (j.val+1)).map (fun i => (i,false))
  let rest := right ++ [(row.2,true)] ++ (windows.before.drop (k.val+1)).flatMap emit ++ windows.after.map (fun i => (i,false))
  have hRows : windows.before = windows.before.take k.val ++ row :: windows.before.drop (k.val+1) :=
    (List.take_append_drop k.val windows.before).symm.trans
      (congrArg ((windows.before.take k.val) ++ ·) (List.drop_eq_getElem_cons k.isLt))
  have hUnretained : row.1 = row.1.take j.val ++ i :: row.1.drop (j.val+1) :=
    (List.take_append_drop j.val row.1).symm.trans
      (congrArg ((row.1.take j.val) ++ ·) (List.drop_eq_getElem_cons j.isLt))
  have hSplit : windows.tagged = prior ++ (i,false)::rest := by
    have h := congrArg (fun rows => rows.flatMap emit ++ windows.after.map (fun i => (i,false))) hRows
    change windows.tagged = _ at h
    rw [h]
    simp only [List.flatMap_append,List.flatMap_cons]
    change (beforeRows ++ (row.1.map (fun i => (i,false)) ++ [(row.2,true)] ++ _) ++ _) = _
    nth_rw 1 [hUnretained]
    simp only [prior,left,right,rest,List.map_append,List.map_cons,List.cons_append,List.append_assoc]
  obtain ⟨hRank,hFit,hHere⟩ := nativeSourceAttemptRank_ofSplit choose K N i false prior rest hSplit
  refine ⟨hRank.trans ?_,hFit,hHere⟩
  have hRowFilter (w : List ℕ × ℕ) : (emit w).filter Prod.snd = [(w.2,true)] := by
    simp [emit,List.filter_map,Function.comp_def]
  simp only [prior,beforeRows,left,List.filter_append,List.filter_flatMap,hRowFilter,List.filter_map,Function.comp_def]
  have hLe : k.val ≤ windows.before.length := k.isLt.le
  simp only [List.length_append,List.length_flatMap,List.length_singleton,List.map_const',List.sum_replicate,
    List.length_take,Nat.min_eq_left hLe,List.filter_false,List.map_nil,List.length_nil,Nat.add_zero,nsmul_eq_mul,Nat.mul_one]
  rfl

/-- Surplus attempts after the last retained position use the final
live width, with their original indices and with no further growth. -/
theorem nativeSourceAttemptRank_inAfter (choose : ℕ → Bool) (K N : ℕ)
    (j : Fin (rspSourceKeepWindows choose K N).after.length) :
    let windows := rspSourceKeepWindows choose K N
    let i := windows.after.get j
    nativeSourceAttemptRank windows i = windows.before.length ∧ i < N ∧ windows.tagged[i]? = some (i,false) := by
  intro windows i
  let emit (w : List ℕ × ℕ) := w.1.map (fun i => (i,false)) ++ [(w.2,true)]
  let prior := windows.before.flatMap emit ++ (windows.after.take j.val).map (fun i => (i,false))
  let rest := (windows.after.drop (j.val+1)).map (fun i => (i,false))
  have hTail : windows.after = windows.after.take j.val ++ i :: windows.after.drop (j.val+1) :=
    (List.take_append_drop j.val windows.after).symm.trans
      (congrArg ((windows.after.take j.val) ++ ·) (List.drop_eq_getElem_cons j.isLt))
  have hSplit : windows.tagged = prior ++ (i,false)::rest := by
    change windows.before.flatMap emit ++ windows.after.map (fun i => (i,false)) = _
    nth_rw 1 [hTail]
    simp only [prior,rest,List.map_append,List.map_cons,List.append_assoc]
  obtain ⟨hRank,hFit,hHere⟩ := nativeSourceAttemptRank_ofSplit choose K N i false prior rest hSplit
  refine ⟨hRank.trans ?_,hFit,hHere⟩
  have hRowFilter (w : List ℕ × ℕ) : (emit w).filter Prod.snd = [(w.2,true)] := by
    simp [emit,List.filter_map,Function.comp_def]
  simp only [prior,List.filter_append,List.filter_flatMap,hRowFilter,List.filter_map,Function.comp_def,
    List.length_append,List.length_flatMap,List.length_singleton,List.map_const',List.sum_replicate,
    List.filter_false,List.map_nil,List.length_nil,Nat.add_zero,nsmul_eq_mul,Nat.mul_one]
  rfl

end QSampVerif.HNTest.NativeLabel
