import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterReplayHistory

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif

open NativeFixedTranscript Distillation CCZInjection
open scoped Classical

noncomputable section

private abbrev W (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- Extend the finite original chronological choice tape by fixed
letters outside its actual window. -/
def MBQCOriginalCopyChoices.table {D : ℕ → Type} (fallback : ∀ j, D j) :
    (k h : ℕ) → MBQCOriginalCopyChoices D k h → ∀ j, D j
  | _,0,_,j => fallback j
  | k,h+1,(a,tail),j => if e : k = j then e ▸ a else table fallback (k+1) h tail j

private theorem collectLate_choiceTable {D : ℕ → Type} (fallback : ∀ j, D j)
    (k h later count : ℕ) (t : MBQCOriginalCopyChoices D (k+1) h) (a : D k) (hLate : k < later) :
    MBQCOriginalCopyChoices.ofFunction (MBQCOriginalCopyChoices.table fallback k (h+1) (a,t)) later count =
      MBQCOriginalCopyChoices.ofFunction (MBQCOriginalCopyChoices.table fallback (k+1) h t) later count := by
  induction count generalizing later with
  | zero => rfl
  | succ count ih =>
    rw [MBQCOriginalCopyChoices.ofFunction,MBQCOriginalCopyChoices.ofFunction,ih (later+1) (by omega)]
    simp only [MBQCOriginalCopyChoices.table,dif_neg (Nat.ne_of_lt hLate)]
    rfl

/-- The original fixed Fourier tape can be recovered in its exact
cast-free chronological list from the corresponding whole-time table. -/
theorem MBQCOriginalCopyChoices.ofFunction_table {D : ℕ → Type} (fallback : ∀ j, D j)
    (k h : ℕ) (t : MBQCOriginalCopyChoices D k h) :
    MBQCOriginalCopyChoices.ofFunction (MBQCOriginalCopyChoices.table fallback k h t) k h = t := by
  induction h generalizing k with
  | zero => cases t; rfl
  | succ h ih =>
    obtain ⟨a,t⟩ := t
    rw [MBQCOriginalCopyChoices.ofFunction,collectLate_choiceTable fallback k h (k+1) h t a (by omega),ih]
    simp only [MBQCOriginalCopyChoices.table]
    rfl

/-- Extend the complete original measured Pauli tape by neutral labels
outside the observed native graph window. -/
def mbqcOriginalRecordedPauliTable {m : ℕ → ℕ} :
    (k h : ℕ) → FutureUseMasks m k h → ∀ j, W m j × W m j
  | _,0,_,_ => (0,0)
  | k,h+1,(a,tail),j => if e : k = j then e ▸ a else mbqcOriginalRecordedPauliTable (k+1) h tail j

private theorem collectLate_padTable {m : ℕ → ℕ} (k h later count : ℕ)
    (t : FutureUseMasks m (k+1) h) (a : W m k × W m k) (hLate : k < later) :
    MBQCOriginalCopyChoices.padTape (mbqcOriginalRecordedPauliTable k (h+1) (a,t)) later count =
      MBQCOriginalCopyChoices.padTape (mbqcOriginalRecordedPauliTable (k+1) h t) later count := by
  induction count generalizing later with
  | zero => rfl
  | succ count ih =>
    rw [MBQCOriginalCopyChoices.padTape,MBQCOriginalCopyChoices.padTape,ih (later+1) (by omega)]
    simp only [mbqcOriginalRecordedPauliTable,dif_neg (Nat.ne_of_lt hLate)]
    rfl

/-- The recorded physical measured Pauli table has exactly the same
varying-width original branch labels as its finite chronological tape. -/
theorem mbqcOriginalRecordedPauliTable_tape {m : ℕ → ℕ} (k h : ℕ) (q : FutureUseMasks m k h) :
    MBQCOriginalCopyChoices.padTape (mbqcOriginalRecordedPauliTable k h q) k h = q := by
  induction h generalizing k with
  | zero => cases q; rfl
  | succ h ih =>
    obtain ⟨a,t⟩ := q
    rw [MBQCOriginalCopyChoices.padTape,collectLate_padTable k h (k+1) h t a (by omega),ih]
    simp only [mbqcOriginalRecordedPauliTable]
    rfl

end

end QSampVerif
