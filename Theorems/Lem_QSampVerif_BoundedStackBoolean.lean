import Theorems.Lem_QSampVerif_BoundedStackWindowAlignment

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2
open scoped Classical

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type} {cap : ℕ}

/-- One-hot wires for the running label, finite state and each occupied stack cell.
Absent labels and absent symbols have all-zero codes. -/
abbrev Field (Γ : K → Type) (Λ σ : Type) (cap : ℕ) :=
  Λ ⊕ σ ⊕ (Σ k : K, Fin cap × Γ k)

def fieldBit (R : Registers Γ Λ σ cap) : Field Γ Λ σ cap → Bool
  | .inl l => decide (R.label = some l)
  | .inr (.inl v) => decide (some R.state = some v)
  | .inr (.inr ⟨k, i, a⟩) => decide (R.bank k i = some a)

private def decode {α : Type} (f : α → Bool) : Option α :=
  if h : ∃ a, f a = true then some h.choose else none

private theorem decode_option {α : Type} (a : Option α) : decode (fun x => decide (a = some x)) = a := by
  cases a with
  | none => simp [decode]
  | some a =>
    have h : ∃ x, decide (some a = some x) = true := ⟨a, by simp⟩
    rw [decode, dif_pos h]
    exact (of_decide_eq_true h.choose_spec).symm

/-- Label and state use the first-cell window. Each stack output uses its own
cell's window. -/
def fieldPosition : Field Γ Λ σ cap → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨_, i, _⟩) => i.val

variable [Fintype Λ] [DecidableEq K]

private def localRegister (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (pos : ℕ) :
    Registers Γ Λ σ (3 * maxReadDepth M + 1) :=
  ⟨R.label, R.state, sampleWindow R.bank (maxReadDepth M) pos⟩

/-- Each input of a fixed-arity slot is one configuration bit or the constant zero
for a cell outside the allocated register. -/
def fieldRoute (M : Λ → Stmt Γ Λ σ) (o : Field Γ Λ σ cap) :
    Field Γ Λ σ (3 * maxReadDepth M + 1) → Option (Field Γ Λ σ cap)
  | .inl l => some (.inl l)
  | .inr (.inl v) => some (.inr (.inl v))
  | .inr (.inr ⟨k, j, a⟩) =>
    let p := (relevantCells (maxReadDepth M) (fieldPosition o)).get
      (Fin.cast (relevantCells_length (maxReadDepth M) (fieldPosition o)).symm j)
    if h : p < cap then some (.inr (.inr ⟨k, ⟨p, h⟩, a⟩)) else none

omit [DecidableEq K] in
private theorem fieldRoute_correct (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (o : Field Γ Λ σ cap)
    (i : Field Γ Λ σ (3 * maxReadDepth M + 1)) :
    ((fieldRoute M o i).map (fieldBit R)).getD false = fieldBit (localRegister M R (fieldPosition o)) i := by
  rcases i with l | (v | ⟨k, j, a⟩)
  · rfl
  · rfl
  · simp only [fieldRoute, fieldBit, localRegister, sampleWindow, readCell]
    split
    · simp only [Option.map_some, Option.getD_some, fieldBit]
    · simp only [Option.map_none, Option.getD_none, reduceCtorEq, decide_false]

/-- The meaning of a wire independently of the register position it targets. -/
abbrev FieldKind (Γ : K → Type) (Λ σ : Type) := Λ ⊕ σ ⊕ (Σ k : K, Γ k)

def fieldKind : Field Γ Λ σ cap → FieldKind Γ Λ σ
  | .inl l => .inl l
  | .inr (.inl v) => .inr (.inl v)
  | .inr (.inr ⟨k, _, a⟩) => .inr (.inr ⟨k, a⟩)

/-- A single Boolean lookup table. The local view of the starting configuration
has fixed width, and the requested output is identified by position and kind. -/
def fieldTableAt (M : Λ → Stmt Γ Λ σ) (cap pos : ℕ) (o : FieldKind Γ Λ σ)
    (r : Field Γ Λ σ (3 * maxReadDepth M + 1) → Bool) : Bool :=
  let label := decode (fun l => r (.inl l))
  let state := decode (fun v => r (.inr (.inl v)))
  match state with
  | none => false
  | some v =>
    let window : Window Γ (maxReadDepth M) := fun k j => decode (fun a => r (.inr (.inr ⟨k, j, a⟩)))
    let next := windowStep M cap pos label v window
    match o with
    | .inl l => decide (next.1 = some l)
    | .inr (.inl a) => decide (some next.2.1 = some a)
    | .inr (.inr ⟨k, a⟩) => decide (next.2.2 k = some a)

def fieldTable (M : Λ → Stmt Γ Λ σ) (o : Field Γ Λ σ cap)
    (r : Field Γ Λ σ (3 * maxReadDepth M + 1) → Bool) : Bool :=
  fieldTableAt M cap (fieldPosition o) (fieldKind o) r

theorem fieldTableAt_eq_class (M : Λ → Stmt Γ Λ σ) (cap pos : ℕ)
    (o : FieldKind Γ Λ σ) (r : Field Γ Λ σ (3 * maxReadDepth M + 1) → Bool)
    (hPos : pos = 0 ∨ pos < cap) :
    let c := windowClass (maxReadDepth M) cap pos
    fieldTableAt M cap pos o r = fieldTableAt M c.1 c.2 o r := by
  dsimp only [fieldTableAt]
  split
  next => rfl
  next v _ =>
    rw [windowStep_eq_class M cap pos _ v _ hPos]

omit [Fintype Λ] [DecidableEq K] in
theorem fieldPosition_valid (o : Field Γ Λ σ cap) : fieldPosition o = 0 ∨ fieldPosition o < cap := by
  rcases o with l | (v | ⟨k, i, a⟩)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr i.isLt

theorem fieldTable_correct (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (o : Field Γ Λ σ cap) :
    fieldTable M o (fun i => ((fieldRoute M o i).map (fieldBit R)).getD false) =
      fieldBit (stepRegisters M R) o := by
  let pos := fieldPosition o
  let loc := localRegister M R pos
  have he : (fun i => ((fieldRoute M o i).map (fieldBit R)).getD false) = fieldBit loc :=
    funext (fieldRoute_correct M R o)
  have hLabel : decode (fun l => fieldBit loc (.inl l)) = R.label := decode_option _
  have hState : decode (fun v => fieldBit loc (.inr (.inl v))) = some R.state := decode_option _
  have hStack : (fun k j => decode (fun a => fieldBit loc (.inr (.inr ⟨k, j, a⟩)))) =
      sampleWindow R.bank (maxReadDepth M) pos := by
    funext k j
    exact decode_option _
  rw [he, fieldTable, fieldTableAt, hLabel, hState]
  simp only [hStack]
  have hNext := windowStep_correct M R pos
  change (match fieldKind o with
    | .inl l => decide ((windowStep M cap pos R.label R.state (sampleWindow R.bank (maxReadDepth M) pos)).1 = some l)
    | .inr (.inl a) =>
      decide (some (windowStep M cap pos R.label R.state (sampleWindow R.bank (maxReadDepth M) pos)).2.1 = some a)
    | .inr (.inr ⟨k, a⟩) =>
      decide ((windowStep M cap pos R.label R.state (sampleWindow R.bank (maxReadDepth M) pos)).2.2 k = some a)) = _
  rw [hNext]
  rcases o with l | (v | ⟨k, j, a⟩)
  · rfl
  · rfl
  · change decide (readCell ((stepRegisters M R).bank k) j.val = some a) = _
    simp only [readCell, dif_pos j.isLt, fieldBit]

variable [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)]

/-- Number of Boolean wires representing the configuration. -/
def fieldCount (Γ : K → Type) (Λ σ : Type) [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)] (cap : ℕ) : ℕ :=
  Fintype.card (Field Γ Λ σ cap)

omit [DecidableEq K] in
theorem fieldCount_eq (cap : ℕ) :
    fieldCount Γ Λ σ cap = Fintype.card Λ + Fintype.card σ + cap * ∑ k, Fintype.card (Γ k) := by
  simp [fieldCount, Field, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Finset.mul_sum, Nat.add_assoc]

private def cellFieldEquiv (cap : ℕ) :
    (Σ k : K, Fin cap × Γ k) ≃ Fin cap × (Σ k : K, Γ k) where
  toFun x := (x.2.1, ⟨x.1, x.2.2⟩)
  invFun x := ⟨x.2.1, (x.1, x.2.2)⟩
  left_inv x := by rcases x with ⟨k,i,a⟩; rfl
  right_inv x := by rcases x with ⟨i,k,a⟩; rfl

private def indexedCell (cap : ℕ) :
    (Σ k : K, Fin cap × Γ k) ≃ Fin (cap * Fintype.card (Σ k : K, Γ k)) :=
  (cellFieldEquiv (Γ := Γ) cap).trans
    (((Equiv.refl (Fin cap)).prodCongr (Fintype.equivFin (Σ k : K, Γ k))).trans finProdFinEquiv)

/-- Wire numbers use fixed enumerations of the labels, local states and symbols.
Stack cells are ordered by increasing position within the configuration. -/
def fieldIndex (cap : ℕ) : Field Γ Λ σ cap ≃ Fin (fieldCount Γ Λ σ cap) :=
  ((Fintype.equivFin Λ).sumCongr
    (((Fintype.equivFin σ).sumCongr (indexedCell (Γ := Γ) cap)).trans finSumFinEquiv)).trans
      (finSumFinEquiv.trans (Fin.castOrderIso (by
        simp [fieldCount_eq (Γ := Γ) (Λ := Λ) (σ := σ), Fintype.card_sigma, Nat.add_assoc])).toEquiv)

omit [DecidableEq K] in
theorem fieldIndex_label (cap : ℕ) (l : Λ) :
    (fieldIndex (Γ := Γ) (Λ := Λ) (σ := σ) cap (.inl l)).val = (Fintype.equivFin Λ l).val := rfl

omit [DecidableEq K] in
theorem fieldIndex_state (cap : ℕ) (s : σ) :
    (fieldIndex (Γ := Γ) (Λ := Λ) (σ := σ) cap (.inr (.inl s))).val =
      Fintype.card Λ + (Fintype.equivFin σ s).val := rfl

omit [DecidableEq K] in
theorem fieldIndex_cell (cap : ℕ) (k : K) (i : Fin cap) (a : Γ k) :
    (fieldIndex (Γ := Γ) (Λ := Λ) (σ := σ) cap (.inr (.inr ⟨k, i, a⟩))).val =
      Fintype.card Λ + (Fintype.card σ +
        ((Fintype.equivFin (Σ k : K, Γ k) ⟨k, a⟩).val + Fintype.card (Σ k : K, Γ k) * i.val)) := rfl

/-- Numerical wiring for the local truth table. Its slot width is fixed by the
machine, while the routed register scales with the stack capacity. -/
def bitRoute (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (o : Fin (fieldCount Γ Λ σ cap)) (i : Fin (fieldCount Γ Λ σ (3 * maxReadDepth M + 1))) :
    Option (Fin (fieldCount Γ Λ σ cap)) :=
  (fieldRoute M ((fieldIndex cap).symm o) ((fieldIndex (3 * maxReadDepth M + 1)).symm i)).map (fieldIndex cap)

/-- Numerical Boolean table for each output bit of a transition. -/
def bitTable (M : Λ → Stmt Γ Λ σ) (cap : ℕ) (o : Fin (fieldCount Γ Λ σ cap))
    (r : Fin (fieldCount Γ Λ σ (3 * maxReadDepth M + 1)) → Bool) : Bool :=
  fieldTable M ((fieldIndex cap).symm o) (r ∘ fieldIndex (3 * maxReadDepth M + 1))

/-- Packaged numerical truth tables available as fixed circuit templates. -/
def classBitTable (M : Λ → Stmt Γ Λ σ)
    (c : WindowClass (maxReadDepth M)) (o : FieldKind Γ Λ σ)
    (r : Fin (fieldCount Γ Λ σ (3 * maxReadDepth M + 1)) → Bool) : Bool :=
  fieldTableAt M c.1 c.2 o (r ∘ fieldIndex (3 * maxReadDepth M + 1))

theorem bitTable_eq_class (M : Λ → Stmt Γ Λ σ) (cap : ℕ) (o : Fin (fieldCount Γ Λ σ cap))
    (r : Fin (fieldCount Γ Λ σ (3 * maxReadDepth M + 1)) → Bool) :
    let f := (fieldIndex cap).symm o
    bitTable M cap o r =
      classBitTable M (windowClass (maxReadDepth M) cap (fieldPosition f)) (fieldKind f) r :=
  fieldTableAt_eq_class M cap _ _ _ (fieldPosition_valid ((fieldIndex cap).symm o))

/-- The numerical encoding of a configuration. -/
def pack (R : Registers Γ Λ σ cap) : Fin (fieldCount Γ Λ σ cap) → Bool :=
  fieldBit R ∘ (fieldIndex cap).symm

theorem bitTable_correct (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (o : Fin (fieldCount Γ Λ σ cap)) :
    bitTable M cap o (fun i => ((bitRoute M cap o i).map (pack R)).getD false) =
      pack (stepRegisters M R) o := by
  unfold bitTable pack
  rw [show (fun i => ((bitRoute M cap o i).map (fieldBit R ∘ (fieldIndex cap).symm)).getD false) ∘
        fieldIndex (3 * maxReadDepth M + 1) =
      fun j => ((fieldRoute M ((fieldIndex cap).symm o) j).map (fieldBit R)).getD false from by
    funext j
    simp only [bitRoute, Function.comp_apply, Equiv.symm_apply_apply, Option.map_map,
      Function.comp_def]]
  exact fieldTable_correct M R _

end

end QSampVerif.BoundedStackExecution
