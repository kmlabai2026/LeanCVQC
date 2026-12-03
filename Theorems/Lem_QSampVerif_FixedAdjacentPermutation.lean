import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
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

theorem fixedAdjacentPositions_inBounds (n i : ℕ) (hi : i ∈ fixedAdjacentPositions n) : i+1 < n := by
  induction n generalizing i with
  | zero => simp [fixedAdjacentPositions] at hi
  | succ n ih =>
    simp only [fixedAdjacentPositions,List.mem_append,List.mem_map,List.mem_range] at hi
    rcases hi with ⟨j,hj,rfl⟩ | hi
    · have h := ih j hj
      omega
    · omega

private theorem adjacentSwitch_map {α β : Type*} (f : α → β) (i : ℕ) (xs : List α) :
    (adjacentSwitch i xs).map f = adjacentSwitch i (xs.map f) := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | succ i ih => cases xs with
    | nil => rfl
    | cons a xs => simp only [adjacentSwitch,List.map_cons,ih]

theorem runAdjacentSwitches_map {α β : Type*} (f : α → β) (steps : List (ℕ × Bool)) (xs : List α) :
    (runAdjacentSwitches steps xs).map f = runAdjacentSwitches steps (xs.map f) := by
  induction steps generalizing xs with
  | nil => rfl
  | cons s rest ih =>
    by_cases h : s.2 = true
    · simp only [runAdjacentSwitches,List.foldl_cons,h,if_true] at ih ⊢
      rw [← adjacentSwitch_map]
      exact ih _
    · simp only [runAdjacentSwitches,List.foldl_cons,h] at ih ⊢
      exact ih _

/-- The fixed switch settings move the original wire `i` to physical
position `π i`. Thus reading the final register uses `π.symm`. -/
theorem runFixedAdjacentPermutation {n : ℕ} (π : Equiv.Perm (Fin n)) :
    runAdjacentSwitches (fixedAdjacentSwitches (List.ofFn π)) (List.finRange n) = List.ofFn π.symm := by
  let src := List.finRange n
  let settings := fixedAdjacentSwitches (List.ofFn π)
  have hSrc : src.map π = List.ofFn π := List.ofFn_eq_map.symm
  have hSorted : (List.ofFn π).insertionSort (· ≤ ·) = src := by
    have hp : ((List.ofFn π).insertionSort (· ≤ ·)).Perm src :=
      (List.perm_insertionSort (· ≤ ·) _).trans (hSrc ▸ π.map_finRange_perm)
    exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _) (List.sortedLT_finRange n).sortedLE.pairwise hp
  have hApplied : (runAdjacentSwitches settings src).map π = src := by
    rw [runAdjacentSwitches_map,hSrc]
    exact (runFixedAdjacentSwitches (List.ofFn π)).trans hSorted
  have hBack := congrArg (List.map π.symm) hApplied
  have hId : (π.symm : Fin n → Fin n) ∘ π = id := funext π.symm_apply_apply
  change ((runAdjacentSwitches settings src).map π).map π.symm = src.map π.symm at hBack
  rw [List.map_map,hId,List.map_id] at hBack
  exact hBack.trans List.ofFn_eq_map.symm

private theorem insertionSwitches_mask (n k : ℕ) (hk : k ≤ n) :
    (insertionSwitches n k).map Prod.snd = List.replicate k true ++ List.replicate (n-k) false := by
  have hN : List.range n = List.range k ++ (List.range (n-k)).map (k+·) := by
    conv_lhs => rw [show n = k+(n-k) by omega]
    rw [List.range_add]
  unfold insertionSwitches
  rw [hN]
  simp only [List.map_map,List.map_append,Function.comp_def]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi _
      have hk' : i < k := by simpa using hi
      simp only [List.getElem_map,List.getElem_range,List.getElem_replicate,decide_eq_true_eq]
      exact hk'
  · apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_replicate,decide_eq_false_iff_not]
      omega

def fixedAdjacentMaskPass (ranks : List ℕ) (i : ℕ) : List Bool :=
  let rest := ranks.drop (i+1)
  let left := (rest.filter fun r => decide (r < ranks.getD i 0)).length
  List.replicate left true ++ List.replicate (rest.length-left) false

/-- Compute the chronological control list directly from the unmodified
rank table. Each pass counts smaller destinations in its original suffix. -/
def fixedAdjacentMaskWord (ranks : List ℕ) : List Bool :=
  (List.range ranks.length).reverse.flatMap (fixedAdjacentMaskPass ranks)

theorem fixedAdjacentMaskWord_eq (ranks : List ℕ) :
    fixedAdjacentMaskWord ranks = (fixedAdjacentSwitches ranks).map Prod.snd := by
  induction ranks with
  | nil => rfl
  | cons r rs ih =>
    have hShift (j : ℕ) : fixedAdjacentMaskPass (r::rs) (j+1) = fixedAdjacentMaskPass rs j := by
      simp only [fixedAdjacentMaskPass,List.drop_succ_cons]
      rfl
    have atHead : fixedAdjacentMaskPass (r::rs) 0 = (insertionSwitches rs.length (rs.filter fun t => decide (t < r)).length).map Prod.snd := by
      rw [insertionSwitches_mask _ _ (List.length_filter_le _ _)]
      rfl
    simp only [fixedAdjacentMaskWord,List.length_cons,List.range_succ_eq_map,List.reverse_cons,← List.map_reverse,
      List.flatMap_append,List.flatMap_map,List.flatMap_singleton,Function.comp_def,hShift,atHead,fixedAdjacentSwitches,List.map_append,
      List.map_map,shiftSwitch]
    change fixedAdjacentMaskWord rs ++ _ = _
    rw [ih]

end QSampVerif
