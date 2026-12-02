import Theorems.Lem_QSampVerif_BrickworkTiles

set_option autoImplicit false

namespace QSampVerif

/-- One edge of the public brickwork template, using zero-based coordinates. -/
inductive BrickworkEdge where
  | vertical (row column : ℕ)
  | horizontal (row column : ℕ)
  deriving DecidableEq

namespace BrickworkEdge

def left : BrickworkEdge → ℕ × ℕ
  | .vertical row column | .horizontal row column => (row, column)

def right : BrickworkEdge → ℕ × ℕ
  | .vertical row column => (row + 1, column)
  | .horizontal row column => (row, column + 1)

def inGrid (rows columns : ℕ) (edge : BrickworkEdge) : Prop :=
  edge.left.1 < rows ∧ edge.left.2 < columns ∧ edge.right.1 < rows ∧ edge.right.2 < columns

end BrickworkEdge

/-- In zero-based coordinates the first matching appears at columns 2 and 4,
and the shifted matching appears at columns 6 and 8, with period 8. -/
def brickworkVertical (row column : ℕ) : Bool :=
  if row % 2 = 0 then decide (column % 8 = 2 ∨ column % 8 = 4)
  else decide (column % 8 = 6 ∨ column % 8 = 0 ∧ column ≠ 0)

/-- Sweep a column by taking all its vertical edges first, in row order, and then
all its outgoing horizontal edges in row order. The output column has no outgoing edges. -/
def brickworkColumnEdges (rows columns column : ℕ) : List BrickworkEdge :=
  (((List.range (rows - 1)).filter fun row => brickworkVertical row column).map
      fun row => .vertical row column) ++
    (if column + 1 < columns then (List.range rows).map (fun row => .horizontal row column) else [])

/-- The entire public edge schedule, determined by the two dimensions. -/
def brickworkEdges (rows columns : ℕ) : List BrickworkEdge :=
  (List.range columns).flatMap (brickworkColumnEdges rows columns)

theorem brickworkEdges_inGrid (rows columns : ℕ) {edge : BrickworkEdge}
    (he : edge ∈ brickworkEdges rows columns) : edge.inGrid rows columns := by
  obtain ⟨column, hColumn, he⟩ := List.mem_flatMap.mp he
  have hc : column < columns := List.mem_range.mp hColumn
  rw [brickworkColumnEdges, List.mem_append] at he
  rcases he with hv | hh
  · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hv
    have hRow : row < rows - 1 := List.mem_range.mp (List.mem_filter.mp hr).1
    change row < rows ∧ column < columns ∧ row + 1 < rows ∧ column < columns
    omega
  · split at hh
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hh
      have hRow : row < rows := List.mem_range.mp hr
      exact ⟨hRow, hc, hRow, by assumption⟩
    · simp at hh

theorem brickworkColumnEdges_length_le (rows columns column : ℕ) :
    (brickworkColumnEdges rows columns column).length ≤ 2 * rows := by
  have hVertical := List.length_filter_le (fun row => brickworkVertical row column) (List.range (rows - 1))
  unfold brickworkColumnEdges
  split <;> simp only [List.length_append, List.length_map, List.length_nil, List.length_range] at * <;> omega

theorem brickworkEdges_length_le (rows columns : ℕ) : (brickworkEdges rows columns).length ≤ 2 * rows * columns := by
  have h (cs : List ℕ) : (cs.flatMap (brickworkColumnEdges rows columns)).length ≤ 2 * rows * cs.length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      exact (Nat.add_le_add (brickworkColumnEdges_length_le rows columns c) ih).trans_eq (Nat.add_comm _ _)
  simpa only [brickworkEdges, List.length_range] using h (List.range columns)

private def advanceWire (col : ℕ) (active : ℕ → ℕ) (row : ℕ) : ℕ → ℕ :=
  Function.update active row (col + 1)

private theorem advanceWires (rows : List ℕ) (column row : ℕ) (active : ℕ → ℕ) :
    (rows.foldl (advanceWire column) active) row = if row ∈ rows then column + 1 else active row := by
  induction rows generalizing active with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    by_cases h : row ∈ ys
    · simp [h]
    · by_cases he : row = y
      · subst y
        simp [h, advanceWire]
      · simp [h, he, advanceWire, Function.update_of_ne he]

/-- In a column's horizontal prefix, rows not yet processed still address the
original live register, and rows already processed address their fresh successor. -/
theorem brickworkHorizontalPrefix (processed : List ℕ) (column row : ℕ) :
    (processed.foldl (advanceWire column) (fun _ => column)) row =
      if row ∈ processed then column + 1 else column := advanceWires _ _ _ _

/-- Each row leaves the column after exactly its own horizontal operation. -/
theorem brickworkHorizontalSweep (rows column row : ℕ) (h : row < rows) :
    ((List.range rows).foldl (advanceWire column) (fun _ => column)) row = column + 1 := by
  rw [brickworkHorizontalPrefix, if_pos (List.mem_range.mpr h)]

/-- The physical verifier starts the next column with every row at its own fresh
successor, so all vertical edges in that column are between live inputs. -/
theorem brickworkLiveColumn (rows column : ℕ) :
    (fun row : Fin rows => ((List.range rows).foldl (advanceWire column) (fun _ => column)) row.val) =
      fun _ => column + 1 := by
  funext row
  exact brickworkHorizontalSweep rows column row.val row.isLt

end QSampVerif
