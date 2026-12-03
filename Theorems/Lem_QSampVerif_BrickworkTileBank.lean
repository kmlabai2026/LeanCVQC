import Theorems.Lem_QSampVerif_BrickworkTileEmission

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

/-- One tile and its actual upper row in the alternating schedule. -/
abbrev BrickworkTilePlacement := ℕ × BrickworkTileInstruction

def BrickworkTileInstruction.index : BrickworkTileInstruction → Fin 7
  | .identity => 0
  | .upperH => 1
  | .lowerH => 2
  | .upperT => 3
  | .lowerT => 4
  | .upperCNOT => 5
  | .lowerCNOT => 6

private def tileAt : Fin 7 → BrickworkTileInstruction :=
  ![.identity,.upperH,.lowerH,.upperT,.lowerT,.upperCNOT,.lowerCNOT]

private theorem tileAt_index (t : BrickworkTileInstruction) : tileAt t.index = t := by
  cases t <;> rfl

def brickworkTilePlacementCode (t : BrickworkTilePlacement) : Str := tup [unary t.1,unary t.2.index.val]

def brickworkTileBankCode (tiles : List BrickworkTilePlacement) : Str :=
  tup (tiles.map brickworkTilePlacementCode)

def brickworkTileBankAngles (rows : ℕ) (tiles : List BrickworkTilePlacement) : List (ZMod 8) :=
  tiles.flatMap fun t => brickworkTileAngles rows t.1 t.2

/-- Only the tile at the addressed row determines the angle codes for
each native two-row gate. -/
def BrickworkPairGate.tilePlacements {rows : ℕ} (g : BrickworkPairGate rows) : List BrickworkTilePlacement :=
  (brickworkNativeTileWord g.instr).map fun t => (g.upper.val,t)

def brickworkCompiledPlacements {n : ℕ} (c : Layered n) : List BrickworkTilePlacement :=
  (brickworkRoutedProgram c).flatMap BrickworkPairGate.tilePlacements

private def stripAngles {rows : ℕ} (hr : 2 ≤ rows) (ss : List (BrickworkStripPair rows)) : List (ZMod 8) :=
  (brickworkAngleColumns hr ss).flatMap List.ofFn

private theorem stripAngles_append {rows : ℕ} (hr : 2 ≤ rows) (ss ts : List (BrickworkStripPair rows)) :
    stripAngles hr (ss++ts) = stripAngles hr ss ++ stripAngles hr ts := by
  simp only [stripAngles,brickworkAngleColumns,realCopyBrickworkActions,List.flatMap_append,List.filterMap_append]

private theorem localTilesAngles {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (ts : List BrickworkTileInstruction) :
    stripAngles hr (ts.map (emitBrickworkTile g)) =
      brickworkTileBankAngles rows (ts.map fun t => (g.upper.val,t)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change stripAngles hr ([emitBrickworkTile g t] ++ ts.map (emitBrickworkTile g)) =
      brickworkTileAngles rows g.upper.val t ++ brickworkTileBankAngles rows (ts.map fun t => (g.upper.val,t))
    rw [stripAngles_append,ih]
    exact congrArg (· ++ brickworkTileBankAngles rows (ts.map fun t => (g.upper.val,t)))
      (brickworkAngleColumns_emitted hr g t)

/-- For an arbitrary compiled circuit, the flattened per-tile bank is
exactly the angle table of the emitted physical strips. The final column
has zero placeholder angles for all rows. -/
theorem brickworkCompiledPlacements_angles {n : ℕ} (c : Layered n) :
    brickworkMBQCAngles (by omega) (brickworkCompiledStrips c) =
      brickworkTileBankAngles (n+2) (brickworkCompiledPlacements c) ++ List.replicate (n+2) 0 := by
  have hr : 2 ≤ n+2 := by omega
  change stripAngles hr ((brickworkRoutedProgram c).flatMap fun g =>
    (brickworkNativeTileWord g.instr).map (emitBrickworkTile g)) ++ List.replicate (n+2) 0 = _
  apply congrArg (· ++ List.replicate (n+2) 0)
  unfold brickworkCompiledPlacements
  induction brickworkRoutedProgram c with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons,stripAngles_append,brickworkTileBankAngles,List.flatMap_append]
    rw [localTilesAngles hr g (brickworkNativeTileWord g.instr),ih]
    rfl

private theorem brickworkIndexedTile_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ rows upper (tile : BrickworkTileInstruction),
      f (tup [unary rows,brickworkTilePlacementCode (upper,tile)]) =
        mbqcAnglesWord (brickworkTileAngles rows upper tile) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose play hPlay hp using (fun j : Fin 7 => brickworkTileAngles_polytime (tileAt j))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let upper := field 0 ∘ field 1
  let tag := field 1 ∘ field 1
  let request (w : Str) := tup [field 0 w,upper w]
  have hReq : PolyTimeComputable request := (hField 0).tup2 ((hField 0).comp (hField 1))
  let codes (w : Str) := tup ((List.ofFn play).map fun g => g (request w))
  have hCodes : PolyTimeComputable codes := by
    have h := tuple_polytime ((List.ofFn play).map fun g => g ∘ request) (by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact (hPlay j).comp hReq)
    simpa only [codes,List.map_map,Function.comp_def] using h
  refine ⟨fun w => lookup (tup [tag w,codes w]),hLookup.comp (((hField 1).comp (hField 1)).tup2 hCodes),?_⟩
  intro rows upperN tile
  let p := brickworkTilePlacementCode (upperN,tile)
  let w := tup [unary rows,p]
  have hP : field 1 w = p := hF 1 ![unary rows,p]
  have hTag : tag w = unary tile.index.val := by
    change field 1 (field 1 w) = _
    rw [hP]
    exact hF 1 ![unary upperN,unary tile.index.val]
  have hReqEq : request w = tup [unary rows,unary upperN] := by
    change tup [field 0 w,field 0 (field 1 w)] = _
    rw [hP,show field 0 w = unary rows from hF 0 ![unary rows,p],
      show field 0 p = unary upperN from hF 0 ![unary upperN,unary tile.index.val]]
  change lookup (tup [tag w,codes w]) = _
  have hCodesEq : codes w = tup (List.ofFn fun j => play j (request w)) := by simp [codes]
  rw [hTag,hCodesEq,hl _ _ (by rw [List.length_ofFn]; exact tile.index.isLt),List.getElem_ofFn,hReqEq,
    hp tile.index,tileAt_index]

/-- Render the entire sparse tile bank from the fixed row count and the
ordered placement records. -/
theorem brickworkTileBankAngles_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ rows (tiles : List BrickworkTilePlacement),
      f (tup [unary rows,brickworkTileBankCode tiles]) = mbqcAnglesWord (brickworkTileBankAngles rows tiles) := by
  obtain ⟨tile,hTile,ht⟩ := brickworkIndexedTile_polytime
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hTile
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => map (join (selfDelim (field 0 w) ++ field 1 w)),
    hMap.comp (hJoin.comp ((StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1))),?_⟩
  intro rows tiles
  change map (join (selfDelim (field 0 (tup [unary rows,brickworkTileBankCode tiles])) ++
    field 1 (tup [unary rows,brickworkTileBankCode tiles]))) = _
  rw [show field 0 (tup [unary rows,brickworkTileBankCode tiles]) = unary rows from hF 0 ![unary rows,brickworkTileBankCode tiles],
    show field 1 (tup [unary rows,brickworkTileBankCode tiles]) = brickworkTileBankCode tiles from
      hF 1 ![unary rows,brickworkTileBankCode tiles],brickworkTileBankCode,hj,hm,List.flatMap_map,List.flatMap_map]
  induction tiles with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,ht rows t.1 t.2,ih]
    simp only [brickworkTileBankAngles,List.flatMap_cons,mbqcAnglesWord,List.map_append,tup,List.flatMap_append]

end QSampVerif
