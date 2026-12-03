import Theorems.Lem_QSampVerif_BrickworkAngleEmission
import Theorems.Lem_QSampVerif_MBQCCompiledPlan
import Theorems.Lem_QSampVerif_FiniteStateReadout

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

def brickworkTileActiveAngles (rows upper : ℕ) (tile : BrickworkTileInstruction) : List (ZMod 8) :=
  (List.ofFn fun col : Fin 4 =>
    paintedBrickworkColumn rows upper (tile.angles.1 col) (tile.angles.2 col)).flatten

/-- The angles of one scheduled pair of strips. Four columns carry the
programmed tile, and four carry the other parity's idle strip. -/
def brickworkTileAngles (rows upper : ℕ) (tile : BrickworkTileInstruction) : List (ZMod 8) :=
  let active := brickworkTileActiveAngles rows upper tile
  let idle : List (ZMod 8) := List.replicate (4*rows) 0
  if upper % 2 = 0 then active++idle else idle++active

private def stripAngleBank {rows : ℕ} (b : Bool) (hle : b.toNat ≤ rows)
    (g : Fin (brickworkPairs rows b.toNat) → BrickworkTileInstruction) : List (ZMod 8) :=
  let leading := b.toNat
  let width := brickworkRowLayout_width rows leading hle
  (List.ofFn fun col : Fin 4 => List.ofFn fun row : Fin rows =>
    orderedBrickworkAngles leading (brickworkPairs rows leading) (brickworkTrailing rows leading) g col
      (Fin.cast width.symm row)).flatten

private theorem stripAngleBank_placed {rows : ℕ} (b : Bool) (hle : b.toNat ≤ rows)
    (j : Fin (brickworkPairs rows b.toNat)) (t : BrickworkTileInstruction) :
    stripAngleBank b hle (brickworkPlacedInstruction j t) =
      brickworkTileActiveAngles rows (b.toNat+2*j.val) t := by
  dsimp only [stripAngleBank,brickworkTileActiveAngles]
  apply congrArg List.flatten
  apply congrArg (List.ofFn (n := 4))
  funext col
  let width := brickworkRowLayout_width rows b.toNat hle
  have h := orderedBrickworkAngles_placed b.toNat (brickworkPairs rows b.toNat)
    (brickworkTrailing rows b.toNat) j t col
  have hcast (i : Fin rows) :
      orderedBrickworkAngles b.toNat (brickworkPairs rows b.toNat) (brickworkTrailing rows b.toNat)
          (brickworkPlacedInstruction j t) col (Fin.cast width.symm i) =
        if i.val = b.toNat+2*j.val then t.angles.1 col else if i.val = b.toNat+2*j.val+1 then t.angles.2 col else 0 := by
    have hi := congrArg (fun w : List (ZMod 8) => w.getD i.val 0) h
    have hb : i.val < (List.ofFn (orderedBrickworkAngles b.toNat (brickworkPairs rows b.toNat)
        (brickworkTrailing rows b.toNat) (brickworkPlacedInstruction j t) col)).length := by
      rw [List.length_ofFn,width]
      exact i.isLt
    rw [List.getD_eq_getElem _ _ hb,List.getElem_ofFn] at hi
    unfold paintedBrickworkColumn at hi
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn,width]; exact i.isLt),List.getElem_ofFn] at hi
    exact hi
  exact congrArg (List.ofFn (n := rows)) (funext hcast)

private theorem stripAngleBank_idle {rows : ℕ} (b : Bool) (hle : b.toNat ≤ rows) :
    stripAngleBank b hle (fun _ => .identity) = List.replicate (4*rows) 0 := by
  have h (col : Fin 4) (row : Fin rows) :
      orderedBrickworkAngles b.toNat (brickworkPairs rows b.toNat) (brickworkTrailing rows b.toNat)
        (fun _ => .identity) col (Fin.cast (brickworkRowLayout_width rows b.toNat hle).symm row) = 0 := by
    unfold orderedBrickworkAngles
    split
    · rename_i side _
      cases side <;> fin_cases col <;> rfl
    · rfl
  unfold stripAngleBank
  simp only [h,List.ofFn_const,List.flatten_replicate_replicate]

private theorem brickworkAngleColumns_pair {rows : ℕ} (hr : 2 ≤ rows) (s : BrickworkStripPair rows) :
    (brickworkAngleColumns hr [s]).flatMap List.ofFn =
      stripAngleBank false (by simp) s.even ++ stripAngleBank true (by simp; omega) s.odd := by
  simp only [brickworkAngleColumns,realCopyBrickworkActions,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.filterMap_append,realCopyStripActions,List.filterMap_cons,RealCopyBrickworkAction.angleColumn,
    List.filterMap_nil,stripAngleBank,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
    List.flatMap_append]
  rfl

/-- Sparse row placement gives exactly the original literal angle program
for an emitted tile, before the complete graph's terminal column. -/
theorem brickworkAngleColumns_emitted {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (t : BrickworkTileInstruction) :
    (brickworkAngleColumns hr [emitBrickworkTile g t]).flatMap List.ofFn =
      brickworkTileAngles rows g.upper.val t := by
  rw [brickworkAngleColumns_pair]
  by_cases he : g.upper.val % 2 = 0
  · rw [show (emitBrickworkTile g t).even = brickworkPlacedInstruction (activePair g 0 he) t by
          simp [emitBrickworkTile,he],
        show (emitBrickworkTile g t).odd = fun _ => .identity by simp [emitBrickworkTile,he]]
    have hIdle : stripAngleBank (rows := rows) true (by change 1 ≤ rows; omega) (fun _ => .identity) =
        List.replicate (4*rows) 0 := stripAngleBank_idle true _
    rw [stripAngleBank_placed]
    erw [hIdle]
    have h := activePair_upper g 0 he
    simp only [Bool.toNat_false,Nat.zero_add,brickworkTileAngles,he,if_true] at *
    rw [h]
  · have ho : g.upper.val % 2 = 1 := by omega
    rw [show (emitBrickworkTile g t).even = fun _ => .identity by simp [emitBrickworkTile,he],
        show (emitBrickworkTile g t).odd = brickworkPlacedInstruction (activePair g 1 ho) t by
          simp [emitBrickworkTile,he]]
    have hIdle : stripAngleBank (rows := rows) false (by simp) (fun _ => .identity) =
        List.replicate (4*rows) 0 := stripAngleBank_idle false _
    erw [hIdle]
    rw [stripAngleBank_placed]
    have h := activePair_upper g 1 ho
    simp only [Bool.toNat_true,brickworkTileAngles,he,if_false] at *
    rw [h]

/-- One fully idle strip pair contributes eight all-zero columns. -/
theorem brickworkAngleColumns_idle {rows : ℕ} (hr : 2 ≤ rows) :
    (brickworkAngleColumns hr [BrickworkStripPair.idle rows]).flatMap List.ofFn =
      List.replicate (8*rows) 0 := by
  rw [brickworkAngleColumns_pair]
  have hEven : stripAngleBank (rows := rows) false (by simp) (fun _ => .identity) = List.replicate (4*rows) 0 :=
    stripAngleBank_idle false _
  have hOdd : stripAngleBank (rows := rows) true (by change 1 ≤ rows; omega) (fun _ => .identity) = List.replicate (4*rows) 0 :=
    stripAngleBank_idle true _
  change stripAngleBank (rows := rows) false _ (fun _ => .identity) ++
    stripAngleBank (rows := rows) true _ (fun _ => .identity) = _
  erw [hEven,hOdd]
  rw [← List.replicate_add]
  congr 1
  omega

private theorem angleWord_append (a b : List (ZMod 8)) :
    mbqcAnglesWord (a++b) = mbqcAnglesWord a ++ mbqcAnglesWord b := by
  simp only [mbqcAnglesWord,List.map_append,tup,List.flatMap_append]

private theorem paintedZeroColumn (rows upper : ℕ) :
    paintedBrickworkColumn rows upper 0 0 = List.replicate rows 0 := by
  unfold paintedBrickworkColumn
  simp

/-- Compile the eight columns of a tile at a specified upper row. The
choice of even or odd strip uses the physical row parity. -/
theorem brickworkTileAngles_polytime (tile : BrickworkTileInstruction) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ rows upper,
      f (tup [unary rows,unary upper]) = mbqcAnglesWord (brickworkTileAngles rows upper tile) := by
  obtain ⟨paint,hPaint,hp⟩ := paintedBrickworkColumn_polytime
  obtain ⟨chooseWord,hChoose,hChooseAt⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let k (s : Str) := StringTransducers.rewriteBits s [] (fun _ => [])
  have hK (s : Str) : PolyTimeComputable (k s) := StringTransducers.rewriteBits_polytime ..
  have hk (s w : Str) : k s w = s := by simp [k,StringTransducers.rewriteBits]
  let col (u l : ZMod 8) (w : Str) :=
    paint (tup [tup [field 1 w,k (brickworkAngleCode u) w,k (brickworkAngleCode l) w],field 0 w])
  have hCol (u l : ZMod 8) : PolyTimeComputable (col u l) := by
    apply hPaint.comp
    apply PolyTimeComputable.tup2 _ (hField 0)
    apply tuple_polytime [field 1,k (brickworkAngleCode u),k (brickworkAngleCode l)]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 1
    · apply hK
    · apply hK
  let active (w : Str) := col (tile.angles.1 0) (tile.angles.2 0) w ++
    (col (tile.angles.1 1) (tile.angles.2 1) w ++
      (col (tile.angles.1 2) (tile.angles.2 2) w ++ col (tile.angles.1 3) (tile.angles.2 3) w))
  have hActive : PolyTimeComputable active := (hCol _ _).append ((hCol _ _).append ((hCol _ _).append (hCol _ _)))
  let idle (w : Str) := col 0 0 w ++ (col 0 0 w ++ (col 0 0 w ++ col 0 0 w))
  have hIdle : PolyTimeComputable idle := (hCol 0 0).append ((hCol 0 0).append ((hCol 0 0).append (hCol 0 0)))
  let parity (w : Str) := unary (((field 1 w).length : ZMod 2).val)
  let advance (s : ZMod 2) (_ : Bool) := s+1
  have hFold (word : Str) (s : ZMod 2) :
      word.foldl advance s = s+(word.length : ZMod 2) := by
    induction word generalizing s with
    | nil => simp
    | cons b tail ih => simp [advance,ih,Nat.cast_succ,add_comm,add_left_comm]
  have hRead : PolyTimeComputable (fun word : Str => unary (word.length : ZMod 2).val) := by
    have hEq (word : Str) : unary (word.foldl advance 0).val = unary (word.length : ZMod 2).val := by
      rw [hFold,zero_add]
    rw [← funext hEq]
    exact FiniteStateReadout.polytime advance (fun r => unary r.val) 0
  have hParity : PolyTimeComputable parity := hRead.comp (hField 1)
  have hTwo : PolyTimeComputable (fun w => tup [active w ++ idle w,idle w ++ active w]) :=
    (hActive.append hIdle).tup2 (hIdle.append hActive)
  refine ⟨fun w => chooseWord (tup [parity w,tup [active w ++ idle w,idle w ++ active w]]),
    hChoose.comp (hParity.tup2 hTwo),?_⟩
  intro rows upper
  let w := tup [unary rows,unary upper]
  have hColEq (u l : ZMod 8) : col u l w = mbqcAnglesWord (paintedBrickworkColumn rows upper u l) := by
    change paint (tup [tup [field 1 w,k (brickworkAngleCode u) w,k (brickworkAngleCode l) w],field 0 w]) = _
    rw [show field 1 w = unary upper from hF 1 ![unary rows,unary upper],
      show field 0 w = unary rows from hF 0 ![unary rows,unary upper],hk,hk]
    exact hp rows upper u l
  have hA : active w = mbqcAnglesWord (brickworkTileActiveAngles rows upper tile) := by
    simp only [active,hColEq,← angleWord_append,brickworkTileActiveAngles,List.ofFn_succ,List.ofFn_zero,
      List.flatten_cons,List.flatten_nil,List.append_nil]
    rfl
  have hI : idle w = mbqcAnglesWord (List.replicate (4*rows) 0) := by
    simp only [idle,hColEq,paintedZeroColumn,← angleWord_append,← List.replicate_add]
    congr 2
    omega
  have hParityEq : parity w = unary (upper%2) := by
    change unary (((field 1 w).length : ZMod 2).val) = _
    rw [show field 1 w = unary upper from hF 1 ![unary rows,unary upper]]
    simp [unary,ZMod.val_natCast]
  change chooseWord (tup [parity w,tup [active w ++ idle w,idle w ++ active w]]) = _
  rw [hParityEq]
  by_cases he : upper%2 = 0
  · rw [he,hChooseAt [active w ++ idle w,idle w ++ active w] 0 (by simp),hA,hI,brickworkTileAngles,if_pos he,
      angleWord_append]
    rfl
  · have hOdd : upper%2 = 1 := by omega
    rw [hOdd,hChooseAt [active w ++ idle w,idle w ++ active w] 1 (by simp),hA,hI,brickworkTileAngles,if_neg he,
      angleWord_append]
    rfl

end QSampVerif
