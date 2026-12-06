import Theorems.Lem_QSampVerif_NativeFourOriginalRosterClear

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace QSampVerif.Distillation.FourOriginalRosterClear

open scoped Classical

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d

variable {jobs d : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ}

/-- Use the original measured width at every chronological roster cut. -/
noncomputable def advanceAt {k : ℕ} (F : FourOriginalRosterClear d width pattern V s k)
    (q : Key (3*fourOriginalRosterWidth d width k)) (y : Word (3*fourOriginalRosterWidth d width k)) :
    FourOriginalRosterClear d width pattern V s (k+1) :=
  if hk : k < jobs*(Order d).length then
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
      simp only [fourOriginalRosterWidth, dif_pos hk]
    F.advance hk (cast (congrArg (fun n => Key (3*n)) hWidth) q) (cast (congrArg (fun n => Word (3*n)) hWidth) y)
  else fun _ => ⟨fun _ => 0, fun _ => true, by simp⟩

theorem advanceAt_support {k : ℕ} (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(Order d).length) (q : Key (3*fourOriginalRosterWidth d width k))
    (y : Word (3*fourOriginalRosterWidth d width k)) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) : ∀ j, ((F.advanceAt q y) j).SupportBound (fault j) := by
  rw [advanceAt, dif_pos hk]
  exact F.advance_support hk _ _ fault hF

theorem advanceAt_bad_eq {k : ℕ} {V' : ∀ j, AddSubgroup (Word (width j))} {s' : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s k) (F' : FourOriginalRosterClear d width pattern V' s' k)
    (q q' : Key (3*fourOriginalRosterWidth d width k)) (y y' : Word (3*fourOriginalRosterWidth d width k))
    (hBad : ∀ i, (F i).bad = (F' i).bad) : ∀ i, (F.advanceAt q y i).bad = (F'.advanceAt q' y' i).bad := by
  unfold advanceAt
  split
  · exact F.advance_bad_eq F' _ _ _ _ _ hBad
  · intro i
    rfl

theorem advanceAt_weight_sum_le {k : ℕ} (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(Order d).length) (hS : s (fourOriginalRosterJob hk) ≠ 0)
    (q : Key (3*fourOriginalRosterWidth d width k)) :
    (∑ y : Word (3*fourOriginalRosterWidth d width k), (F.advanceAt q y).weight) ≤ F.weight := by
  simp only [advanceAt, dif_pos hk]
  let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
    simp only [fourOriginalRosterWidth, dif_pos hk]
  let E := Equiv.cast (congrArg (fun n => Word (3*n)) hWidth)
  let q' := cast (congrArg (fun n => Key (3*n)) hWidth) q
  let mass y := (F.advance hk q' y).weight
  change (∑ y, mass (E y)) ≤ F.weight
  rw [Equiv.sum_comp E mass]
  exact F.advance_weight_sum_le hk hS q'

/-- Accumulate the clear frontiers in the literal Four roster order. -/
noncomputable def history (F : FourOriginalRosterClear d width pattern V s 0)
    (q : ∀ k, Key (3*fourOriginalRosterWidth d width k)) :
    (k : ℕ) → (∀ i : Fin k, Word (3*fourOriginalRosterWidth d width i.val)) → FourOriginalRosterClear d width pattern V s k
  | 0,_ => F
  | k+1,y => (history F q k (fun i => y i.castSucc)).advanceAt (q k) (y (Fin.last k))

theorem history_support (F : FourOriginalRosterClear d width pattern V s 0)
    (q : ∀ k, Key (3*fourOriginalRosterWidth d width k)) (k : ℕ) (hk : k ≤ jobs*(Order d).length)
    (y : ∀ i : Fin k, Word (3*fourOriginalRosterWidth d width i.val)) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) : ∀ j, ((F.history q k y) j).SupportBound (fault j) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    exact (F.history q k (fun i => y i.castSucc)).advanceAt_support (Nat.lt_of_succ_le hk) _ _ fault
      (ih (Nat.le_of_succ_le hk) (fun i => y i.castSucc))

theorem history_bad_eq {V' : ∀ j, AddSubgroup (Word (width j))} {s' : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s 0) (F' : FourOriginalRosterClear d width pattern V' s' 0)
    (q q' : ∀ k, Key (3*fourOriginalRosterWidth d width k)) (k : ℕ)
    (y y' : ∀ i : Fin k, Word (3*fourOriginalRosterWidth d width i.val)) (hBad : ∀ i, (F i).bad = (F' i).bad) :
    ∀ i, (F.history q k y i).bad = (F'.history q' k y' i).bad := by
  induction k with
  | zero => exact hBad
  | succ k ih =>
    exact (F.history q k (fun i => y i.castSucc)).advanceAt_bad_eq (F'.history q' k (fun i => y' i.castSucc))
      _ _ _ _ (ih (fun i => y i.castSucc) (fun i => y' i.castSucc))

/-- On a fixed original Pauli tape, all chronological clear refinements
have total weight at most the entering weight of the full roster. -/
theorem history_weight_sum_le (F : FourOriginalRosterClear d width pattern V s 0)
    (q : ∀ k, Key (3*fourOriginalRosterWidth d width k)) (hS : ∀ j, s j ≠ 0)
    (k : ℕ) (hk : k ≤ jobs*(Order d).length) :
    (∑ y : ∀ i : Fin k, Word (3*fourOriginalRosterWidth d width i.val), (F.history q k y).weight) ≤ F.weight := by
  induction k with
  | zero => simp [history]
  | succ k ih =>
    let Tape := ∀ i : Fin k, Word (3*fourOriginalRosterWidth d width i.val)
    let Last := Word (3*fourOriginalRosterWidth d width k)
    let E := (Equiv.prodComm Tape Last).trans
      (Fin.snocEquiv (fun i : Fin (k+1) => Word (3*fourOriginalRosterWidth d width i.val)))
    rw [← E.sum_comp, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun y _ => ?_).trans (ih (Nat.le_of_succ_le hk))
    calc
      _ = ∑ a : Last, ((F.history q k y).advanceAt (q k) a).weight := by
        apply Finset.sum_congr rfl
        intro a _
        have hTape : (fun i : Fin k => E (y,a) i.castSucc) = y := by
          funext i
          change Fin.snoc (α := fun j : Fin (k+1) => Word (3*fourOriginalRosterWidth d width j.val)) y a i.castSucc = y i
          exact Fin.snoc_castSucc _ _ _
        have hLast : E (y,a) (Fin.last k) = a := by
          change Fin.snoc (α := fun j : Fin (k+1) => Word (3*fourOriginalRosterWidth d width j.val)) y a (Fin.last k) = a
          exact Fin.snoc_last _ _
        rw [history,hTape,hLast]
      _ ≤ _ := (F.history q k y).advanceAt_weight_sum_le (Nat.lt_of_succ_le hk) (hS _) (q k)

end QSampVerif.Distillation.FourOriginalRosterClear
