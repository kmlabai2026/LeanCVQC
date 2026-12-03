import Theorems.Lem_QSampVerif_MBQCEdgeRuntime
import Theorems.Lem_QSampVerif_BrickworkSchedule

set_option autoImplicit false

namespace QSampVerif

open MBQCPadWord

/-- Real angles and trap colors are private. Both choices use the same
public brickwork edge schedule. -/
inductive MBQCCopyChoice where
  | real (angle : ℕ → ℕ → ZMod 8)
  | trap (color : Bool)

def MBQCCopyChoice.mode (choice : MBQCCopyChoice) (row column : ℕ) : MBQCHorizontalMode :=
  match choice with
  | .real angle => .real (angle row column)
  | .trap color => .trap (decide ((row+column)%2 = 1) == color)

theorem MBQCCopyChoice.mode_trap {rows columns : ℕ} (color : Bool) (row : Fin rows)
    (column : Fin columns) :
    (MBQCCopyChoice.trap color).mode row.val column.val =
      .trap (TrapCopy.brickColor (row,column) == color) := rfl

/-- Private initial keys plus the indexed mask coins and ordered raw replies.
Keys at a vertex can depend only on horizontal reports in earlier columns. -/
structure MBQCCopyReplay where
  rows : ℕ
  choice : MBQCCopyChoice
  initial : ℕ → ℕ → Key
  mask : ℕ → ℕ → Bool
  report : ℕ → ℕ → Bool

namespace MBQCCopyReplay

def updatedBit (B : MBQCCopyReplay) (row : ℕ) : ℕ → ZMod 2
  | 0 => (B.initial row 0).1
  | column+1 =>
    let initial := (B.initial row (column+1)).1
    match B.choice with
    | .real _ => initial + decodedTeleportBit (B.report row column) ((B.mask row column).toNat : ZMod 2)
    | .trap _ => initial

/-- Direct replay of a key at the beginning of its column. A previous
horizontal edge contributes its left X key and its own report. -/
def enteringKey (B : MBQCCopyReplay) (row : ℕ) : ℕ → Key
  | 0 => B.initial row 0
  | column+1 => (mbqcHorizontalResult (B.choice.mode row column)
      (B.updatedBit row column,0) (B.initial row (column+1)) (B.mask row column) (B.report row column)).1

@[simp] theorem enteringKey_bit (B : MBQCCopyReplay) (row column : ℕ) :
    (B.enteringKey row column).1 = B.updatedBit row column := by
  cases column with
  | zero => rfl
  | succ c =>
    cases h : B.choice <;>
      simp only [enteringKey,updatedBit,MBQCCopyChoice.mode,mbqcHorizontalResult,
        mbqcCZKeys,updateCZ,teleportOutputKeyEquiv,h]
    all_goals rfl

private theorem vertical_adjacent (row column : ℕ) (h : brickworkVertical row column = true) :
    brickworkVertical (row+1) column = false := by
  have hParity : row % 2 = 0 ∨ row % 2 = 1 := by omega
  rcases hParity with hr | hr
  · have hs : (row+1)%2 = 1 := by omega
    rw [brickworkVertical,if_pos hr] at h
    have hColumn := of_decide_eq_true h
    rw [brickworkVertical,if_neg (show (row+1)%2 ≠ 0 by omega)]
    exact decide_eq_false (by omega)
  · have hs : (row+1)%2 = 0 := by omega
    rw [brickworkVertical,if_neg (show row%2 ≠ 0 by omega)] at h
    have hColumn := of_decide_eq_true h
    rw [brickworkVertical,if_pos hs]
    exact decide_eq_false (by omega)

def verticalMate (rows row column : ℕ) : Option ℕ :=
  if row+1 < rows && brickworkVertical row column then some (row+1)
  else if 0 < row && brickworkVertical (row-1) column then some (row-1)
  else none

theorem verticalMate_upper {rows row column : ℕ} (hRow : row+1 < rows)
    (hEdge : brickworkVertical row column = true) :
    verticalMate rows row column = some (row+1) := by
  simp [verticalMate,hRow,hEdge]

theorem verticalMate_lower {rows row column : ℕ} (hEdge : brickworkVertical row column = true) :
    verticalMate rows (row+1) column = some row := by
  simp [verticalMate,vertical_adjacent row column hEdge,hEdge]

/-- Vertical matching leaves X keys untouched and adjusts each T key once. -/
def horizontalKey (B : MBQCCopyReplay) (row column : ℕ) : Key :=
  match verticalMate B.rows row column with
  | none => B.enteringKey row column
  | some mate => (mbqcCZKeys (B.enteringKey row column) (B.enteringKey mate column)).1

@[simp] theorem horizontalKey_bit (B : MBQCCopyReplay) (row column : ℕ) :
    (B.horizontalKey row column).1 = B.updatedBit row column := by
  unfold horizontalKey
  split <;> simp [mbqcCZKeys,updateCZ]

/-- Both endpoints' replays give the same simultaneous vertical update. -/
theorem horizontalKey_pair (B : MBQCCopyReplay) {row column : ℕ} (hRow : row+1 < B.rows)
    (hEdge : brickworkVertical row column = true) :
    (B.horizontalKey row column,B.horizontalKey (row+1) column) =
      mbqcCZKeys (B.enteringKey row column) (B.enteringKey (row+1) column) := by
  simp only [horizontalKey,verticalMate_upper hRow hEdge,verticalMate_lower (rows := B.rows) hEdge]
  rfl

/-- After a horizontal report, direct replay agrees exactly with the
ordinary edge-by-edge verifier update. -/
theorem enteringKey_horizontal (B : MBQCCopyReplay) (row column : ℕ) :
    B.enteringKey row (column+1) =
      (mbqcHorizontalResult (B.choice.mode row column) (B.horizontalKey row column)
        (B.initial row (column+1)) (B.mask row column) (B.report row column)).1 := by
  rw [enteringKey]
  generalize B.choice.mode row column = choice
  cases choice <;> simp only [mbqcHorizontalResult,mbqcCZKeys,updateCZ,horizontalKey_bit]

/-- The actual horizontal message uses the key at that edge and the untouched
successor's initial key. The trap result is kept private through the sweep. -/
def horizontalMessage (B : MBQCCopyReplay) (row column : ℕ) : ZMod 8 :=
  mbqcHorizontalInstruction (B.choice.mode row column) (B.horizontalKey row column)
    (B.initial row (column+1)) (B.mask row column)

def accepts (B : MBQCCopyReplay) (columns : ℕ) : Bool :=
  ((List.range (columns-1)).flatMap fun column => (List.range B.rows).map fun row => (row,column)).all fun p =>
    (mbqcHorizontalResult (B.choice.mode p.1 p.2) (B.horizontalKey p.1 p.2)
      (B.initial p.1 (p.2+1)) (B.mask p.1 p.2) (B.report p.1 p.2)).2

/-- The terminal column also gets its public vertical matching before the
private verifier computes the Pauli downgrade. -/
def outputKey (B : MBQCCopyReplay) (columns row : ℕ) : Key := B.horizontalKey row (columns-1)

end MBQCCopyReplay

end QSampVerif
