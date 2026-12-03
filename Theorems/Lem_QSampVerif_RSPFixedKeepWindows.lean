import Theorems.Lem_QSampVerif_RSPIndexedReplay

set_option autoImplicit false

namespace QSampVerif.HNTest

/-- Each retained call is preceded by its original intervening attempts.
The final window contains every test or surplus preparation after the
last retained call, even when there is a shortage. -/
structure RSPKeepWindows where
  before : List (List ℕ × ℕ)
  after : List ℕ

def rspKeepWindows (endAttempt : ℕ) : ℕ → List ℕ → RSPKeepWindows
  | begin, [] => ⟨[], List.range' begin (endAttempt-begin)⟩
  | begin, i :: kept =>
    let next := rspKeepWindows endAttempt (i+1) kept
    ⟨(List.range' begin (i-begin),i) :: next.before, next.after⟩

def RSPKeepWindows.flatten (windows : RSPKeepWindows) : List ℕ :=
  (windows.before.flatMap (fun w => w.1 ++ [w.2])) ++ windows.after

theorem rspKeepWindows_retained (endAttempt begin : ℕ) (kept : List ℕ) :
    (rspKeepWindows endAttempt begin kept).before.map Prod.snd = kept := by
  induction kept generalizing begin with
  | nil => rfl
  | cons i kept ih => simp only [rspKeepWindows,List.map_cons,ih]

theorem rspKeepWindows_flatten (endAttempt begin : ℕ) (kept : List ℕ)
    (hBegin : begin ≤ endAttempt) (hBounds : ∀ i ∈ kept, begin ≤ i ∧ i < endAttempt)
    (hOrder : kept.Pairwise (· < ·)) :
    (rspKeepWindows endAttempt begin kept).flatten = List.range' begin (endAttempt-begin) := by
  induction kept generalizing begin with
  | nil => rfl
  | cons i kept ih =>
    obtain ⟨hip,hiN⟩ := hBounds i List.mem_cons_self
    obtain ⟨hEarlier,hKept⟩ := List.pairwise_cons.mp hOrder
    have hNext (j : ℕ) (hj : j ∈ kept) : i+1 ≤ j ∧ j < endAttempt :=
      ⟨hEarlier j hj, (hBounds j (List.mem_cons_of_mem _ hj)).2⟩
    have hRest := ih (i+1) (by omega) hNext hKept
    change ((List.range' begin (i-begin) ++ [i]) ++
      (rspKeepWindows endAttempt (i+1) kept).before.flatMap (fun w => w.1 ++ [w.2])) ++
      (rspKeepWindows endAttempt (i+1) kept).after = _
    rw [List.append_assoc]
    change (List.range' begin (i-begin) ++ [i]) ++ (rspKeepWindows endAttempt (i+1) kept).flatten = _
    rw [hRest, List.append_assoc]
    have hAt : begin + (i-begin) = i := by omega
    have hLen : (i-begin) + (1 + (endAttempt-(i+1))) = endAttempt-begin := by omega
    calc
      _ = List.range' begin (i-begin) ++ List.range' i (1 + (endAttempt-(i+1))) := by
        rw [show 1 + (endAttempt-(i+1)) = (endAttempt-(i+1)) + 1 by omega,List.range'_succ]
        rfl
      _ = List.range' begin (endAttempt-begin) := by
        simpa only [hAt,hLen] using
          (List.range'_append_1 (s := begin) (m := i-begin) (n := 1+(endAttempt-(i+1))))

/-- Partition the original fixed-length source experiment using its
private keep choices. The resulting replay covers every attempt in
chronological order, and it designates exactly the retained positions. -/
def rspSourceKeepWindows (choose : ℕ → Bool) (K attempts : ℕ) : RSPKeepWindows :=
  rspKeepWindows attempts 0 (rspKeptIndices choose K attempts)

theorem rspSourceKeepWindows_spec (choose : ℕ → Bool) (K attempts : ℕ) :
    let windows := rspSourceKeepWindows choose K attempts
    windows.before.map Prod.snd = rspKeptIndices choose K attempts ∧ windows.flatten = List.range attempts := by
  dsimp only [rspSourceKeepWindows]
  refine ⟨rspKeepWindows_retained _ _ _,?_⟩
  rw [rspKeepWindows_flatten _ _ _ (Nat.zero_le _) ?_ ?_]
  · exact List.range_eq_range'.symm
  · intro i hi
    exact ⟨Nat.zero_le _,List.mem_range.mp (List.mem_of_mem_filter (List.mem_of_mem_take hi))⟩
  · exact (List.pairwise_lt_range.filter _).take

end QSampVerif.HNTest
