import Theorems.Lem_QSampVerif_BoundedStackNativeStep
import Theorems.Lem_QSampVerif_UnaryFixedDivision

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 UnaryTupleArithmetic

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

def fieldHeader (Λ σ : Type) [Fintype Λ] [Fintype σ] : ℕ := Fintype.card Λ + Fintype.card σ

def cellStride (Γ : K → Type) [∀ k, Fintype (Γ k)] : ℕ := Fintype.card (Σ k : K, Γ k)

omit [DecidableEq K] in
theorem fieldCount_affine (cap : ℕ) :
    fieldCount Γ Λ σ cap = fieldHeader Λ σ + cap * cellStride Γ := by
  rw [fieldCount_eq]
  simp [fieldHeader, cellStride, Fintype.card_sigma]

/-- Cell position and fixed symbol kind from an arbitrarily large wire number. -/
def positionNumber (Γ : K → Type) (Λ σ : Type) [∀ k, Fintype (Γ k)] [Fintype Λ] [Fintype σ] (i : ℕ) : ℕ :=
  (i - fieldHeader Λ σ) / cellStride Γ

def kindNumber (Γ : K → Type) (Λ σ : Type) [∀ k, Fintype (Γ k)] [Fintype Λ] [Fintype σ] (i : ℕ) : ℕ :=
  if i < fieldHeader Λ σ then i else fieldHeader Λ σ + (i - fieldHeader Λ σ) % cellStride Γ

omit [DecidableEq K] in
def kindField : FieldKind Γ Λ σ ≃ Field Γ Λ σ 1 where
  toFun
    | .inl l => .inl l
    | .inr (.inl v) => .inr (.inl v)
    | .inr (.inr ⟨k, a⟩) => .inr (.inr ⟨k, 0, a⟩)
  invFun := fieldKind
  left_inv x := by rcases x with l | (v | ⟨k, a⟩) <;> rfl
  right_inv x := by
    rcases x with l | (v | ⟨k, i, a⟩)
    · rfl
    · rfl
    · have hi : i = 0 := Subsingleton.elim ..
      subst i
      rfl

def kindIndex : FieldKind Γ Λ σ ≃ Fin (fieldCount Γ Λ σ 1) :=
  kindField.trans (fieldIndex 1)

omit [DecidableEq K] in
private theorem fieldNumber_components {cap : ℕ} (o : Field Γ Λ σ cap) :
    positionNumber Γ Λ σ (fieldIndex cap o).val = fieldPosition o ∧
      kindNumber Γ Λ σ (fieldIndex cap o).val = (kindIndex (fieldKind o)).val := by
  rcases o with l | (v | ⟨k, p, a⟩)
  · rw [fieldIndex_label]
    have h := (Fintype.equivFin Λ l).isLt
    have hn : (Fintype.equivFin Λ l).val < fieldHeader Λ σ := by unfold fieldHeader; omega
    simp [positionNumber, kindNumber, fieldPosition, Nat.sub_eq_zero_of_le hn.le, hn,
      kindIndex, kindField, fieldKind, fieldIndex_label]
  · rw [fieldIndex_state]
    have h := (Fintype.equivFin σ v).isLt
    have hn : Fintype.card Λ + (Fintype.equivFin σ v).val < fieldHeader Λ σ := by unfold fieldHeader; omega
    simp [positionNumber, kindNumber, fieldPosition, Nat.sub_eq_zero_of_le hn.le, hn,
      kindIndex, kindField, fieldKind, fieldIndex_state]
  · rw [fieldIndex_cell]
    let aIdx := (Fintype.equivFin (Σ k : K, Γ k) ⟨k, a⟩).val
    have hIdx : aIdx < cellStride Γ := (Fintype.equivFin (Σ k : K, Γ k) ⟨k, a⟩).isLt
    have hPos : 0 < cellStride Γ := by omega
    change positionNumber Γ Λ σ (Fintype.card Λ + (Fintype.card σ + (aIdx + cellStride Γ * p.val))) = p.val ∧
      kindNumber Γ Λ σ (Fintype.card Λ + (Fintype.card σ + (aIdx + cellStride Γ * p.val))) =
        (kindIndex (.inr (.inr ⟨k, a⟩))).val
    rw [show Fintype.card Λ + (Fintype.card σ + (aIdx + cellStride Γ * p.val)) =
        fieldHeader Λ σ + (aIdx + cellStride Γ * p.val) from by simp [fieldHeader, Nat.add_assoc]]
    have hge : ¬fieldHeader Λ σ + (aIdx + cellStride Γ * p.val) < fieldHeader Λ σ := by omega
    refine ⟨?_, ?_⟩
    · simp only [positionNumber, Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ hPos,
        Nat.div_eq_of_lt hIdx, zero_add]
    · rw [kindNumber, if_neg hge, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hIdx]
      change fieldHeader Λ σ + aIdx = (fieldIndex 1 (.inr (.inr ⟨k, 0, a⟩))).val
      rw [fieldIndex_cell]
      simp [fieldHeader, aIdx, Nat.add_assoc]

omit [DecidableEq K] in
theorem fieldPosition_eq_number (cap : ℕ) (i : Fin (fieldCount Γ Λ σ cap)) :
    fieldPosition ((fieldIndex cap).symm i) = positionNumber Γ Λ σ i := by
  rw [← (fieldNumber_components ((fieldIndex cap).symm i)).1, Equiv.apply_symm_apply]

omit [DecidableEq K] in
theorem fieldKind_eq_number (cap : ℕ) (i : Fin (fieldCount Γ Λ σ cap)) :
    (kindIndex (fieldKind ((fieldIndex cap).symm i))).val = kindNumber Γ Λ σ i := by
  rw [← (fieldNumber_components ((fieldIndex cap).symm i)).2, Equiv.apply_symm_apply]

abbrev tableClassCount (M : Λ → Stmt Γ Λ σ) : ℕ :=
  (4 * maxReadDepth M + 3) * (2 * maxReadDepth M + 2) * fieldCount Γ Λ σ 1

def tableClassIndex (M : Λ → Stmt Γ Λ σ) :
    WindowClass (maxReadDepth M) × FieldKind Γ Λ σ ≃ Fin (tableClassCount M) :=
  ((finProdFinEquiv.prodCongr kindIndex).trans finProdFinEquiv)

def tableClassNumber (M : Λ → Stmt Γ Λ σ) (cap i : ℕ) : ℕ :=
  let pos := positionNumber Γ Λ σ i
  let c := windowClass (maxReadDepth M) cap pos
  kindNumber Γ Λ σ i + fieldCount Γ Λ σ 1 *
    (c.2.val + (2 * maxReadDepth M + 2) * c.1.val)

omit [DecidableEq K] in
theorem tableClassNumber_eq_index (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (i : Fin (fieldCount Γ Λ σ cap)) :
    tableClassNumber M cap i =
      (tableClassIndex M (windowClass (maxReadDepth M) cap (fieldPosition ((fieldIndex cap).symm i)),
        fieldKind ((fieldIndex cap).symm i))).val := by
  rw [fieldPosition_eq_number, tableClassNumber, ← fieldKind_eq_number cap i]
  rfl

omit [DecidableEq K] in
theorem tableClassNumber_bound (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (i : Fin (fieldCount Γ Λ σ cap)) :
    tableClassNumber M cap i < tableClassCount M := by
  rw [tableClassNumber_eq_index]
  exact Fin.isLt _

theorem bitTable_eq_classNumber (M : Λ → Stmt Γ Λ σ) (cap : ℕ) (i : Fin (fieldCount Γ Λ σ cap)) :
    let c := (tableClassIndex M).symm ⟨tableClassNumber M cap i, tableClassNumber_bound M cap i⟩
    bitTable M cap i = classBitTable M c.1 c.2 := by
  funext r
  have hIndex : (⟨tableClassNumber M cap i, tableClassNumber_bound M cap i⟩ : Fin (tableClassCount M)) =
      tableClassIndex M (windowClass (maxReadDepth M) cap (fieldPosition ((fieldIndex cap).symm i)),
        fieldKind ((fieldIndex cap).symm i)) := Fin.ext (tableClassNumber_eq_index M cap i)
  rw [hIndex, Equiv.symm_apply_apply]
  exact bitTable_eq_class M cap i r

omit [DecidableEq K] in
theorem fieldCount_hasProgram {k : ℕ} {cap : (Fin k → ℕ) → ℕ} (hCap : HasProgram cap) :
    HasProgram (fun a => fieldCount Γ Λ σ (cap a)) := by
  have he : (fun a => fieldCount Γ Λ σ (cap a)) =
      fun a => fieldHeader Λ σ + cap a * cellStride Γ := funext (fun _ => fieldCount_affine _)
  rw [he]
  exact add (constant _) (mul hCap (constant _))

omit [DecidableEq K] in
theorem positionNumber_hasProgram {k : ℕ} {i : (Fin k → ℕ) → ℕ} (hi : HasProgram i) :
    HasProgram (fun a => positionNumber Γ Λ σ (i a)) :=
  UnaryFixedDivision.div (sub hi (constant _)) _

omit [DecidableEq K] in
theorem kindNumber_hasProgram {k : ℕ} {i : (Fin k → ℕ) → ℕ} (hi : HasProgram i) :
    HasProgram (fun a => kindNumber Γ Λ σ (i a)) :=
  ifLt hi (constant _) hi (add (constant _) (UnaryFixedDivision.mod (sub hi (constant _)) _))

omit [DecidableEq K] in
theorem tableClassNumber_hasProgram {k : ℕ} (M : Λ → Stmt Γ Λ σ)
    {cap i : (Fin k → ℕ) → ℕ} (hCap : HasProgram cap) (hi : HasProgram i) :
    HasProgram (fun a => tableClassNumber M (cap a) (i a)) := by
  let D := maxReadDepth M
  let pos := fun a => positionNumber Γ Λ σ (i a)
  have hPos : HasProgram pos := positionNumber_hasProgram hi
  let repCap := fun a => ((windowClass D (cap a) (pos a)).1).val
  let repPos := fun a => ((windowClass D (cap a) (pos a)).2).val
  have hRepCap : HasProgram repCap := by
    have he : repCap = fun a => if pos a < 2 * D + 1 then Min.min (cap a) (4 * D + 2)
        else 2 * D + 1 + Min.min (cap a - pos a) (D + 1) := by
      funext a
      by_cases h : pos a < 2 * D + 1
      · simp only [repCap, windowClass, dif_pos h, if_pos h]
      · simp only [repCap, windowClass, dif_neg h, if_neg h]
    rw [he]
    exact ifLt hPos (constant _) (min hCap (constant _))
      (add (constant _) (min (sub hCap hPos) (constant _)))
  have hRepPos : HasProgram repPos := by
    have he : repPos = fun a => if pos a < 2 * D + 1 then pos a else 2 * D + 1 := by
      funext a
      by_cases h : pos a < 2 * D + 1
      · simp only [repPos, windowClass, dif_pos h, if_pos h]
      · simp only [repPos, windowClass, dif_neg h, if_neg h]
    rw [he]
    exact ifLt hPos (constant _) hPos (constant _)
  exact add (kindNumber_hasProgram hi) (mul (constant _) (add hRepPos (mul (constant _) hRepCap)))

/-- Address calculation for the configurable cells of a local stack window. -/
def relevantNumber (radius pos j : ℕ) : ℕ :=
  if j < radius then j else pos - radius + (j - radius)

private theorem relevantNumber_eq_get (radius pos : ℕ) (j : Fin (3 * radius + 1)) :
    relevantNumber radius pos j =
      (relevantCells radius pos).get (Fin.cast (relevantCells_length radius pos).symm j) := by
  rw [List.get_eq_getElem]
  have hj : j.val < (relevantCells radius pos).length := by
    rw [relevantCells_length]
    exact j.isLt
  change relevantNumber radius pos j = (relevantCells radius pos)[j.val]
  simp only [relevantNumber, relevantCells]
  by_cases h : j.val < radius
  · rw [if_pos h, List.getElem_append_left (by simpa using h), List.getElem_range]
  · rw [if_neg h, List.getElem_append_right (by simpa using Nat.le_of_not_gt h),
      List.getElem_map, List.getElem_range, List.length_range]

/-- The cell address of an input to a local transition slot. -/
def routePosition (M : Λ → Stmt Γ Λ σ) (i j : ℕ) : ℕ :=
  relevantNumber (maxReadDepth M) (positionNumber Γ Λ σ i) (positionNumber Γ Λ σ j)

/-- Numerical routing function used by the transition circuit serializer. -/
def routeNumber (M : Λ → Stmt Γ Λ σ) (cap i j : ℕ) : Option ℕ :=
  if j < fieldHeader Λ σ then some j
  else
    let pos := routePosition M i j
    if pos < cap then some (kindNumber Γ Λ σ j + cellStride Γ * pos) else none

omit [DecidableEq K] in
theorem bitRoute_eq_number (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (i : Fin (fieldCount Γ Λ σ cap)) (j : Fin (lookupArity M)) :
    (bitRoute M cap i j).map Fin.val = routeNumber M cap i j := by
  obtain ⟨v, rfl⟩ := (fieldIndex (Γ := Γ) (Λ := Λ) (σ := σ) (3 * maxReadDepth M + 1)).surjective j
  simp only [bitRoute, Equiv.symm_apply_apply, Option.map_map]
  rcases v with l | (v | ⟨k, p, a⟩)
  · have hl : (Fintype.equivFin Λ l).val < fieldHeader Λ σ := by
      have h := (Fintype.equivFin Λ l).isLt
      unfold fieldHeader
      omega
    simp [routeNumber, fieldRoute, fieldIndex_label, hl]
  · have hv : Fintype.card Λ + (Fintype.equivFin σ v).val < fieldHeader Λ σ := by
      have h := (Fintype.equivFin σ v).isLt
      unfold fieldHeader
      omega
    simp [routeNumber, fieldRoute, fieldIndex_state, hv]
  · let u : Field Γ Λ σ (3 * maxReadDepth M + 1) := .inr (.inr ⟨k, p, a⟩)
    have hu := fieldNumber_components u
    have hj : ¬(fieldIndex _ u).val < fieldHeader Λ σ := by
      simp only [u, fieldIndex_cell, fieldHeader]
      omega
    simp only [routeNumber, if_neg hj, routePosition, hu.1, hu.2, u, fieldPosition, fieldKind]
    rw [← fieldPosition_eq_number cap i, relevantNumber_eq_get]
    split
    next h =>
      rw [fieldRoute, dif_pos h]
      simp [fieldIndex_cell, kindIndex, kindField, cellStride, Nat.add_assoc]
    next h =>
      rw [fieldRoute, dif_neg h]
      rfl

omit [DecidableEq K] in
theorem routePosition_hasProgram {k : ℕ} (M : Λ → Stmt Γ Λ σ)
    {i j : (Fin k → ℕ) → ℕ} (hi : HasProgram i) (hj : HasProgram j) :
    HasProgram (fun a => routePosition M (i a) (j a)) := by
  have hp := positionNumber_hasProgram (Γ := Γ) (Λ := Λ) (σ := σ) hi
  have hq := positionNumber_hasProgram (Γ := Γ) (Λ := Λ) (σ := σ) hj
  exact ifLt hq (constant _) hq (add (sub hp (constant _)) (sub hq (constant _)))


end

end QSampVerif.BoundedStackExecution
