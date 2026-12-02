import Theorems.Lem_QSampVerif_BrickworkCompilation
import Theorems.Lem_QSampVerif_RealCopyBrickworkRun

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Public row addresses select the two angles of each programmed tile.
Unpaired endpoints always propagate with zero measurement angles. -/
def orderedBrickworkAngles (leading pairs trailing : ℕ) (g : Fin pairs → BrickworkTileInstruction)
    (column : Fin 4) (row : Fin (leading + (pairs * 2 + trailing))) : ZMod 8 :=
  match (brickworkRowAddresses leading pairs trailing).symm row with
  | .inl (j, side) => if side then (g j).angles.2 column else (g j).angles.1 column
  | .inr _ => 0

private theorem orderedBrickworkHorizontal_eq (leading pairs trailing : ℕ)
    (g : Fin pairs → BrickworkTileInstruction) (column : Fin 4) :
    let e := brickworkRowGrouping leading pairs trailing
    realCopyLogicalHorizontal (orderedBrickworkAngles leading pairs trailing g column) =
      (brickworkStripHorizontal (Unpaired := Fin leading ⊕ Fin trailing) g column).submatrix e e := by
  rw [realCopyLogicalHorizontal, brickworkRowGrouping_rowTensor]
  simp [orderedBrickworkAngles, brickworkStripHorizontal, brickworkStep]

private theorem orderedBrickworkStrip_sweep (leading pairs trailing : ℕ)
    (g : Fin pairs → BrickworkTileInstruction) :
    let J j := realCopyLogicalHorizontal (orderedBrickworkAngles leading pairs trailing g j)
    let V := realCopyVerticalMatching leading pairs trailing
    orderedBrickworkStrip leading pairs trailing g = V * (J 3 * J 2) * V * (J 1 * J 0) := by
  simp only [orderedBrickworkStrip, orderedBrickworkHorizontal_eq, realCopyVerticalMatching,
    Matrix.submatrix_mul_equiv, brickworkStrip]
  rfl

private theorem reindexHorizontal {w rows : ℕ} (h : w = rows) (a : Fin w → ZMod 8) :
    realCopyLogicalHorizontal (a ∘ Fin.cast h.symm) =
      brickworkReindexStrip h (realCopyLogicalHorizontal a) := by
  subst rows
  ext x y
  rfl

private theorem leading_le_rows {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) : shifted.toNat ≤ rows := by
  cases shifted <;> simp <;> omega

/-- The public strip executes four horizontal teleportation columns. Its
vertical CZ matching is used after the second and fourth columns. -/
def realCopyStripActions {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (g : Fin (brickworkPairs rows shifted.toNat) → BrickworkTileInstruction) :
    List (RealCopyBrickworkAction rows) :=
  let leading := shifted.toNat
  let width := brickworkRowLayout_width rows leading (leading_le_rows hr shifted)
  let H j := RealCopyBrickworkAction.horizontal fun row =>
    orderedBrickworkAngles leading (brickworkPairs rows leading) (brickworkTrailing rows leading) g j
      (Fin.cast width.symm row)
  let V := RealCopyBrickworkAction.vertical shifted
  [H 0, H 1, V, H 2, H 3, V]

set_option maxHeartbeats 1000000 in
theorem realCopyStripActions_logical {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (g : Fin (brickworkPairs rows shifted.toNat) → BrickworkTileInstruction) :
    realCopyBrickworkLogicalProduct hr (realCopyStripActions hr shifted g) =
      brickworkStripOn (leading_le_rows hr shifted) g := by
  let leading := shifted.toNat
  let width := brickworkRowLayout_width rows leading (leading_le_rows hr shifted)
  have hV : realCopyVerticalOn hr shifted = brickworkReindexStrip width
      (realCopyVerticalMatching leading (brickworkPairs rows leading) (brickworkTrailing rows leading)) := rfl
  have hH (k : Fin 4) :
      realCopyLogicalHorizontal (fun row => orderedBrickworkAngles leading (brickworkPairs rows leading)
        (brickworkTrailing rows leading) g k (Fin.cast width.symm row)) =
        brickworkReindexStrip width
          (realCopyLogicalHorizontal (orderedBrickworkAngles leading (brickworkPairs rows leading)
            (brickworkTrailing rows leading) g k)) :=
    reindexHorizontal (rows := rows) width
      (orderedBrickworkAngles leading (brickworkPairs rows leading) (brickworkTrailing rows leading) g k)
  simp only [realCopyBrickworkLogicalProduct, realCopyStripActions, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Matrix.mul_one, RealCopyBrickworkAction.logical]
  rw [hV, hH, hH, hH, hH]
  simp only [brickworkStripOn, orderedBrickworkStrip_sweep, brickworkReindexStrip,
    Matrix.submatrix_mul_equiv, Matrix.mul_assoc]
  rfl

private theorem realCopyLogicalProduct_append {rows : ℕ} (hr : 2 ≤ rows)
    (xs ys : List (RealCopyBrickworkAction rows)) :
    realCopyBrickworkLogicalProduct hr (xs ++ ys) =
      realCopyBrickworkLogicalProduct hr ys * realCopyBrickworkLogicalProduct hr xs := by
  simp [realCopyBrickworkLogicalProduct, List.reverse_append, List.prod_append]

/-- Decode each pair of compiled strips into the actual horizontal and vertical
actions on their public columns. The even strip always precedes the odd one. -/
def realCopyBrickworkActions {rows : ℕ} (hr : 2 ≤ rows) (ss : List (BrickworkStripPair rows)) :
    List (RealCopyBrickworkAction rows) :=
  ss.flatMap fun s => realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd

theorem realCopyBrickworkActions_logical {rows : ℕ} (hr : 2 ≤ rows) (ss : List (BrickworkStripPair rows)) :
    realCopyBrickworkLogicalProduct hr (realCopyBrickworkActions hr ss) =
      brickworkStripPairProduct hr ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change realCopyBrickworkLogicalProduct hr ((realCopyStripActions hr false s.even ++
      realCopyStripActions hr true s.odd) ++ realCopyBrickworkActions hr ss) = _
    rw [realCopyLogicalProduct_append, realCopyLogicalProduct_append, ih,
      realCopyStripActions_logical, realCopyStripActions_logical]
    simp [brickworkStripPairProduct, BrickworkStripPair.operator]

end QSampVerif
