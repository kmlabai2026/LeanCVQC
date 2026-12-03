import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace QSampVerif

/-- One neighboring switch on the list of wire positions. -/
def adjacentSwitch {α : Type*} : ℕ → List α → List α
  | 0,a::b::rest => b::a::rest
  | i+1,a::rest => a :: adjacentSwitch i rest
  | _,rest => rest

def runAdjacentSwitches {α : Type*} (steps : List (ℕ × Bool)) (wires : List α) : List α :=
  steps.foldl (fun w s => if s.2 then adjacentSwitch s.1 w else w) wires

private def shiftSwitch (s : ℕ × Bool) : ℕ × Bool := (s.1+1,s.2)

private theorem runAdjacentShift {α : Type*} (steps : List (ℕ × Bool)) (a : α) (xs : List α) :
    runAdjacentSwitches (steps.map shiftSwitch) (a::xs) = a :: runAdjacentSwitches steps xs := by
  induction steps generalizing xs with
  | nil => rfl
  | cons s steps ih =>
    cases s with
    | mk i b =>
      cases b <;> simp only [runAdjacentSwitches,List.map_cons,List.foldl_cons,shiftSwitch,
        Bool.false_eq_true,if_true,if_false,adjacentSwitch] <;> exact ih _

private def insertionSwitches (n stops : ℕ) : List (ℕ × Bool) :=
  (List.range n).map fun j => (j,decide (j < stops))

private theorem allSwitchesOff {α : Type*} (positions : List ℕ) (xs : List α) :
    runAdjacentSwitches (positions.map fun j => (j,false)) xs = xs := by
  induction positions with
  | nil => rfl
  | cons j rest ih => exact ih

private theorem runInsertionSwitches {α : Type*} (a : α) (xs : List α) (stops : ℕ) (h : stops ≤ xs.length) :
    runAdjacentSwitches (insertionSwitches xs.length stops) (a::xs) = xs.take stops ++ a :: xs.drop stops := by
  induction xs generalizing stops with
  | nil => simp [insertionSwitches,runAdjacentSwitches]
  | cons b xs ih =>
    cases stops with
    | zero =>
      simpa only [insertionSwitches,Nat.not_lt_zero,decide_false,List.take_zero,List.nil_append,List.drop_zero] using
        allSwitchesOff (List.range (b::xs).length) (a::b::xs)
    | succ k =>
      have hK : k ≤ xs.length := by simpa using h
      have hTail : ((List.range xs.length).map Nat.succ).map (fun j => (j,decide (j < k+1))) =
          (insertionSwitches xs.length k).map shiftSwitch := by
        simp only [insertionSwitches,List.map_map,Function.comp_def,shiftSwitch,Nat.succ_lt_succ_iff]
      unfold insertionSwitches
      rw [List.length_cons,List.range_succ_eq_map,List.map_cons,hTail]
      change runAdjacentSwitches ((insertionSwitches xs.length k).map shiftSwitch) (b::a::xs) = _
      rw [runAdjacentShift,ih k hK]
      rfl

private theorem orderedInsert_eq_position {α : Type*} [LinearOrder α] (a : α) (xs : List α)
    (h : xs.Pairwise (· ≤ ·)) :
    let rank := (xs.filter fun b => decide (b < a)).length
    xs.orderedInsert (· ≤ ·) a = xs.take rank ++ a :: xs.drop rank := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hs := List.pairwise_cons.mp h
    by_cases hab : a ≤ b
    · have hTail : xs.filter (fun c => decide (c < a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc hc'
        exact (not_lt_of_ge (hab.trans (hs.1 c hc))) (of_decide_eq_true hc')
      simp [List.orderedInsert_cons_of_le _ _ hab,not_lt_of_ge hab,hTail]
    · have hba : b < a := lt_of_not_ge hab
      simp only [List.orderedInsert_cons,hab,if_false,List.filter_cons,decide_eq_true_eq,hba,if_true,
        List.length_cons,List.take_succ_cons,List.drop_succ_cons,List.cons_append]
      exact congrArg (b::·) (ih hs.2)

/-- Fixed insertion-sort network. The left wire at each slot follows only
the public register size. Enable bits use the secret destination ranks in
the original order, even though preceding switches have already run. -/
def fixedAdjacentSwitches {α : Type*} [LinearOrder α] : List α → List (ℕ × Bool)
  | [] => []
  | a::xs => (fixedAdjacentSwitches xs).map shiftSwitch ++
      insertionSwitches xs.length (xs.filter fun b => decide (b < a)).length

def fixedAdjacentPositions : ℕ → List ℕ
  | 0 => []
  | n+1 => (fixedAdjacentPositions n).map (·+1) ++ List.range n

theorem fixedAdjacentSwitches_positions {α : Type*} [LinearOrder α] (xs : List α) :
    (fixedAdjacentSwitches xs).map Prod.fst = fixedAdjacentPositions xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [fixedAdjacentSwitches,List.map_append,List.map_map,Function.comp_def,shiftSwitch,
      insertionSwitches,List.length_cons,fixedAdjacentPositions]
    rw [← ih,List.map_map]
    simp [Function.comp_def]

theorem fixedAdjacentPositions_length_le (n : ℕ) : (fixedAdjacentPositions n).length ≤ n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [fixedAdjacentPositions,List.length_append,List.length_map,List.length_range]
    nlinarith

theorem runFixedAdjacentSwitches {α : Type*} [LinearOrder α] (xs : List α) :
    runAdjacentSwitches (fixedAdjacentSwitches xs) xs = xs.insertionSort (· ≤ ·) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let sorted := xs.insertionSort (· ≤ ·)
    have hPerm : sorted.Perm xs := List.perm_insertionSort (· ≤ ·) xs
    have hOrder : sorted.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) xs
    have hCount : (xs.filter fun b => decide (b < a)).length = (sorted.filter fun b => decide (b < a)).length :=
      (hPerm.filter _).length_eq.symm
    have hLen : (xs.filter fun b => decide (b < a)).length ≤ sorted.length := by
      rw [hCount]
      exact List.length_filter_le _ _
    have hCut : runAdjacentSwitches ((fixedAdjacentSwitches xs).map shiftSwitch ++
        insertionSwitches xs.length (xs.filter fun b => decide (b < a)).length) (a::xs) =
        runAdjacentSwitches (insertionSwitches xs.length (xs.filter fun b => decide (b < a)).length)
          (runAdjacentSwitches ((fixedAdjacentSwitches xs).map shiftSwitch) (a::xs)) := by
      simp only [runAdjacentSwitches,List.foldl_append]
    unfold fixedAdjacentSwitches
    rw [hCut,runAdjacentShift,ih,← hPerm.length_eq]
    change runAdjacentSwitches (insertionSwitches sorted.length _) (a::sorted) = _
    rw [runInsertionSwitches a sorted _ hLen,hCount,List.insertionSort_cons]
    exact (orderedInsert_eq_position a sorted hOrder).symm

end QSampVerif
