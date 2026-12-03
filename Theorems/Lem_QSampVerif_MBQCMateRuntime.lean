import Theorems.Lem_QSampVerif_MBQCCopyReplay
import Theorems.Lem_QSampVerif_BrickworkEdgeStream

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

def mbqcHasNextRow (rows row col : ℕ) : Bool := decide (row+1 < rows) && brickworkVertical row col

def mbqcHasPreviousRow (row col : ℕ) : Bool := decide (0 < row) && brickworkVertical (row-1) col

/-- The two local matching flags are generated from the public graph
dimensions and coordinates, using exactly the graph's vertical predicate. -/
theorem mbqcMateFlags_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ rows row col : ℕ, f (input (![rows,row,col] : Fin 3 → ℕ)) =
      [mbqcHasNextRow rows row col,mbqcHasPreviousRow row col] := by
  obtain ⟨test,hTest,ht⟩ := brickworkVertical_polytime
  obtain ⟨down,hDown,hd⟩ := ifLt (add (argument (1 : Fin 3)) (constant 1)) (argument 0) (constant 1) (constant 0)
  obtain ⟨up,hUp,hu⟩ := ifLt (constant 0) (argument (1 : Fin 3)) (constant 1) (constant 0)
  obtain ⟨previous,hPrevious,hp⟩ := sub (argument (1 : Fin 3)) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let downTest (w : Str) := test (tup [field 1 w,field 2 w])
  let upTest (w : Str) := test (tup [previous w,field 2 w])
  let conjunct (w : Str) := [decide (w.length = 2)]
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 2 conjunct
  have hBool (a b : Bool) : flag (unary a.toNat ++ unary b.toNat) = [a && b] := by
    rw [hf _ (by cases a <;> cases b <;> decide)]
    cases a <;> cases b <;> rfl
  let withDown (w : Str) := flag (down w ++ downTest w)
  let withUp (w : Str) := flag (up w ++ upTest w)
  have hWithDown : PolyTimeComputable withDown := hFlag.comp (hDown.append (hTest.comp ((hField 1).tup2 (hField 2))))
  have hWithUp : PolyTimeComputable withUp := hFlag.comp (hUp.append (hTest.comp (hPrevious.tup2 (hField 2))))
  refine ⟨fun w => withDown w ++ withUp w,hWithDown.append hWithUp,?_⟩
  intro rows row col
  let a : Fin 3 → ℕ := ![rows,row,col]
  let w := input a
  have h₁ : field 1 w = unary row := hF 1 (fun j => unary (a j))
  have h₂ : field 2 w = unary col := hF 2 (fun j => unary (a j))
  have hd' : down w = unary (decide (row+1 < rows)).toNat := by
    rw [show down w = unary (if row+1 < rows then 1 else 0) from hd a]
    by_cases h : row+1<rows <;> simp [h]
  have hu' : up w = unary (decide (0 < row)).toNat := by
    rw [show up w = unary (if 0 < row then 1 else 0) from hu a]
    by_cases h : 0<row <;> simp [h]
  change withDown w ++ withUp w = _
  dsimp only [withDown,withUp,upTest,downTest]
  rw [hd',hu',h₁,h₂,show previous w = unary (row-1) from hp a,ht,ht,hBool,hBool]
  rfl

def mbqcMateKey (next previous : Bool) (self nextKey prevKey : Key) : Key :=
  if next then (mbqcCZKeys self nextKey).1
  else if previous then (mbqcCZKeys self prevKey).1
  else self

/-- The two adjacent rows suffice to compute the pad after the vertical
matching in this column. The row after the boundary can be replaced by
the last row because that candidate is unused. -/
theorem MBQCCopyReplay.horizontalKey_local (B : MBQCCopyReplay) (row col : ℕ) :
    B.horizontalKey row col = mbqcMateKey (mbqcHasNextRow B.rows row col) (mbqcHasPreviousRow row col)
      (B.enteringKey row col) (B.enteringKey (min (row+1) (B.rows-1)) col) (B.enteringKey (row-1) col) := by
  by_cases next : row+1 < B.rows ∧ brickworkVertical row col = true
  · have hm : min (row+1) (B.rows-1) = row+1 := min_eq_left (by have h := next.1; omega)
    simp [MBQCCopyReplay.horizontalKey,MBQCCopyReplay.verticalMate,mbqcHasNextRow,mbqcMateKey,next,hm]
  · by_cases previous : 0 < row ∧ brickworkVertical (row-1) col = true <;>
      simp [MBQCCopyReplay.horizontalKey,MBQCCopyReplay.verticalMate,mbqcHasNextRow,mbqcHasPreviousRow,mbqcMateKey,next,previous]

def mbqcMateKeyBits (next previous : Bool) (current nextKey previousKey : Key) : Qubits 14 :=
  @Fin.addCases 2 12 (fun _ => Bool) ![next,previous]
    (@Fin.addCases 4 8 (fun _ => Bool) (keyBits current)
      (@Fin.addCases 4 4 (fun _ => Bool) (keyBits nextKey) (keyBits previousKey)))

theorem mbqcMateKeyBits_word (next previous : Bool) (current nextKey previousKey : Key) :
    List.ofFn (mbqcMateKeyBits next previous current nextKey previousKey) =
      [next,previous] ++ word current ++ word nextKey ++ word previousKey := by
  simp only [mbqcMateKeyBits,word,List.ofFn_succ]
  rfl

/-- Update the command key for one row after the public vertical matching. -/
theorem mbqcMateKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (next previous : Bool) (self nextKey prevKey : Key),
      f (List.ofFn (mbqcMateKeyBits next previous self nextKey prevKey)) = word (mbqcMateKey next previous self nextKey prevKey) := by
  let decode (b : Qubits 14) :=
    let keys (j : Fin 12) := b (Fin.natAdd 2 j)
    let tail (j : Fin 8) := keys (Fin.natAdd 4 j)
    word (mbqcMateKey (b 0) (b 1) (readKey fun j => keys (Fin.castAdd 8 j))
      (readKey fun j => tail (Fin.castAdd 4 j)) (readKey fun j => tail (Fin.natAdd 4 j)))
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime decode
  refine ⟨f,hf,fun next prev a b c => (h _).trans ?_⟩
  simp only [decode,mbqcMateKeyBits,Fin.addCases_left,Fin.addCases_right,readKey_bits]
  rfl

end QSampVerif
