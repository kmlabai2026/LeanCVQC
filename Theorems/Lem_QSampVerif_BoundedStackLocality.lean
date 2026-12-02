import Theorems.Lem_QSampVerif_BoundedStackExecution

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2

variable {K Λ σ : Type} {Γ : K → Type} {cap : ℕ}

/-- A statement can move a requested cell by at most this many positions and
inspect only this many entries from the tops of the stacks. -/
def readDepth : Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q => readDepth q + 1
  | .load _ q => readDepth q
  | .branch _ q₁ q₂ => max (readDepth q₁) (readDepth q₂)
  | .goto _ | .halt => 0

/-- Cells that can affect one bank position: a prefix for branch decisions and
a window around the requested cell for shifts. -/
def Relevant (radius pos index : ℕ) : Prop :=
  index < radius ∨ (pos ≤ index + radius ∧ index ≤ pos + radius)

private theorem relevant_mono {r r' p j : ℕ} (h : r ≤ r') (hj : Relevant r p j) : Relevant r' p j := by
  unfold Relevant at *
  omega

private theorem relevant_pred {r p j : ℕ} (hj : Relevant r p j) : Relevant (r + 1) p (j - 1) := by
  unfold Relevant at *
  omega

private theorem relevant_succ {r p j : ℕ} (hj : Relevant r p j) : Relevant (r + 1) p (j + 1) := by
  unfold Relevant at *
  omega

/-- An explicit list of dependencies for one output cell. The list length is
independent of the overall stack capacity. -/
def relevantCells (radius pos : ℕ) : List ℕ :=
  List.range radius ++ (List.range (2 * radius + 1)).map (fun j => pos - radius + j)

theorem relevant_mem {radius pos index : ℕ} (h : Relevant radius pos index) :
    index ∈ relevantCells radius pos := by
  rcases h with hp | ⟨hl, hr⟩
  · exact List.mem_append_left _ (List.mem_range.mpr hp)
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨index - (pos - radius), List.mem_range.mpr (by omega), by omega⟩

theorem relevantCells_length (radius pos : ℕ) : (relevantCells radius pos).length = 3 * radius + 1 := by
  simp only [relevantCells, List.length_append, List.length_range, List.length_map]
  omega

private def agree (B C : Bank Γ cap) (radius pos : ℕ) : Prop :=
  ∀ k i, Relevant radius pos i → readCell (B k) i = readCell (C k) i

private theorem agree_mono {B C : Bank Γ cap} {r r' p : ℕ} (h : agree B C r' p) (hr : r ≤ r') :
    agree B C r p := fun k i hi => h k i (relevant_mono hr hi)

private theorem agree_head {B C : Bank Γ cap} {r p : ℕ} (h : agree B C (r + 1) p) (k : K) :
    readCell (B k) 0 = readCell (C k) 0 := h k 0 (.inl (Nat.zero_lt_succ r))

private theorem readCell_congr {α : Type} (B C : Fin cap → Option α) (i : ℕ)
    (h : ∀ hi : i < cap, B ⟨i, hi⟩ = C ⟨i, hi⟩) :
    readCell B i = readCell C i := by
  by_cases hi : i < cap
  · simpa only [readCell, dif_pos hi] using h hi
  · simp only [readCell, dif_neg hi]

variable [DecidableEq K]

private theorem agree_push {B C : Bank Γ cap} {r p : ℕ} (h : agree B C (r + 1) p)
    (k : K) (a : Γ k) :
    agree (Function.update B k (pushCell a (B k))) (Function.update C k (pushCell a (C k))) r p := by
  intro j i hi
  by_cases he : j = k
  · subst j
    simp only [Function.update_self]
    apply readCell_congr
    intro hIn
    simp only [pushCell]
    split
    · rfl
    · exact h k (i - 1) (relevant_pred hi)
  · simp only [Function.update_of_ne he]
    exact (agree_mono h (Nat.le_succ _)) j i hi

private theorem agree_pop {B C : Bank Γ cap} {r p : ℕ} (h : agree B C (r + 1) p) (k : K) :
    agree (Function.update B k (popCell (B k))) (Function.update C k (popCell (C k))) r p := by
  intro j i hi
  by_cases he : j = k
  · subst j
    simp only [Function.update_self]
    apply readCell_congr
    intro hIn
    exact h k (i + 1) (relevant_succ hi)
  · simp only [Function.update_of_ne he]
    exact (agree_mono h (Nat.le_succ _)) j i hi

/-- Exact locality of a bounded machine statement. One finite truth table for
its label, state, and each output cell needs only the local window and a prefix
from each stack, irrespective of the number of cells allocated to that stack. -/
theorem runStmt_local (q : Stmt Γ Λ σ) (v : σ) (B C : Bank Γ cap) (pos : ℕ)
    (h : ∀ k i, i ∈ relevantCells (readDepth q) pos → readCell (B k) i = readCell (C k) i) :
    let a := runStmt q v B
    let b := runStmt q v C
    a.label = b.label ∧ a.state = b.state ∧ ∀ k, readCell (a.bank k) pos = readCell (b.bank k) pos := by
  suffices hLocal : ∀ (q : Stmt Γ Λ σ) (v : σ) (B C : Bank Γ cap),
      agree B C (readDepth q) pos →
      let a := runStmt q v B
      let b := runStmt q v C
      a.label = b.label ∧ a.state = b.state ∧ ∀ k, readCell (a.bank k) pos = readCell (b.bank k) pos by
    exact hLocal q v B C (fun k i hi => h k i (relevant_mem hi))
  intro q
  induction q with
  | push k f q ih =>
    intro v B C h
    exact ih v _ _ (agree_push h k (f v))
  | peek k f q ih =>
    intro v B C h
    simp only [runStmt, agree_head h k]
    exact ih _ _ _ (agree_mono h (Nat.le_succ _))
  | pop k f q ih =>
    intro v B C h
    simp only [runStmt, agree_head h k]
    exact ih _ _ _ (agree_pop h k)
  | load f q ih =>
    intro v B C h
    exact ih (f v) B C h
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v B C h
    cases he : f v with
    | true => simpa only [runStmt, he, Bool.cond_true] using ih₁ v B C (agree_mono h (le_max_left _ _))
    | false => simpa only [runStmt, he, Bool.cond_false] using ih₂ v B C (agree_mono h (le_max_right _ _))
  | goto _ | halt =>
    intro v B C h
    exact ⟨rfl, rfl, fun k => h k pos (.inr ⟨by simp, by simp⟩)⟩

/-- A fixed-size sample of every bank around one requested cell. -/
abbrev Window (Γ : K → Type) (radius : ℕ) :=
  ∀ k : K, Fin (3 * radius + 1) → Option (Γ k)

def sampleWindow (B : Bank Γ cap) (radius pos : ℕ) : Window Γ radius :=
  fun k j => readCell (B k) ((relevantCells radius pos).get
    (Fin.cast (relevantCells_length radius pos).symm j))

private def extendWindow (radius pos : ℕ) (W : Window Γ radius) : Bank Γ cap :=
  fun k i =>
    if h : i.val ∈ relevantCells radius pos then
      W k (Fin.cast (relevantCells_length radius pos)
        ⟨(relevantCells radius pos).idxOf i.val, List.idxOf_lt_length_iff.mpr h⟩)
    else none

omit [DecidableEq K] in
private theorem readCell_extendSample (B : Bank Γ cap) (radius pos : ℕ) (k : K) (i : ℕ)
    (hi : i ∈ relevantCells radius pos) :
    readCell (extendWindow (cap := cap) radius pos (sampleWindow B radius pos) k) i = readCell (B k) i := by
  apply readCell_congr
  intro hIn
  simp only [extendWindow, dif_pos hi, sampleWindow, Fin.cast_cast, Fin.cast_eq_self,
    List.get_eq_getElem, List.getElem_idxOf, readCell, dif_pos hIn]

/-- A label-independent bound on the number of positions needed from each bank. -/
def maxReadDepth [Fintype Λ] (M : Λ → Stmt Γ Λ σ) : ℕ := Finset.univ.sup (readDepth ∘ M)

private theorem runStmt_local_ge (q : Stmt Γ Λ σ) (v : σ) (B C : Bank Γ cap) (radius pos : ℕ)
    (hSize : readDepth q ≤ radius)
    (h : ∀ k i, i ∈ relevantCells radius pos → readCell (B k) i = readCell (C k) i) :
    let a := runStmt q v B
    let b := runStmt q v C
    a.label = b.label ∧ a.state = b.state ∧ ∀ k, readCell (a.bank k) pos = readCell (b.bank k) pos := by
  apply runStmt_local
  intro k i hi
  apply h k i
  simp only [relevantCells, List.mem_append, List.mem_map, List.mem_range] at hi ⊢
  rcases hi with hi | ⟨j, hj, rfl⟩
  · exact .inl (hi.trans_le hSize)
  · exact .inr ⟨pos - readDepth q + j - (pos - radius), by omega, by omega⟩

/-- The next label, finite state, and one cell in each stack, decoded from a
sample with dimensions independent of the total number of cells allocated. -/
def windowStep [Fintype Λ] (M : Λ → Stmt Γ Λ σ) (cap pos : ℕ) (label : Option Λ) (state : σ)
    (W : Window Γ (maxReadDepth M)) : Option Λ × σ × (∀ k, Option (Γ k)) :=
  let next := stepRegisters M (⟨label, state, extendWindow (cap := cap) (maxReadDepth M) pos W⟩)
  (next.label, next.state, fun k => readCell (next.bank k) pos)

/-- Every transition output can be computed by a truth table on the local state
and a fixed number of input symbols, for any stack register capacity. -/
theorem windowStep_correct [Fintype Λ] (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (pos : ℕ) :
    let next := stepRegisters M R
    windowStep M cap pos R.label R.state (sampleWindow R.bank (maxReadDepth M) pos) =
      (next.label, next.state, fun k => readCell (next.bank k) pos) := by
  rcases R with ⟨label, v, B⟩
  cases label with
  | none =>
    have h : ∀ k, readCell (extendWindow (cap := cap) (maxReadDepth M) pos
        (sampleWindow B (maxReadDepth M) pos) k) pos = readCell (B k) pos :=
      fun k => readCell_extendSample B (maxReadDepth M) pos k pos (relevant_mem (.inr ⟨by omega, by omega⟩))
    exact Prod.ext rfl (Prod.ext rfl (funext h))
  | some l =>
    have hMax : readDepth (M l) ≤ maxReadDepth M :=
      Finset.le_sup (f := readDepth ∘ M) (Finset.mem_univ l)
    have h := runStmt_local_ge (M l) v _ B (maxReadDepth M) pos hMax
      (readCell_extendSample B (maxReadDepth M) pos)
    exact Prod.ext h.1 (Prod.ext h.2.1 (funext h.2.2))

end QSampVerif.BoundedStackExecution
