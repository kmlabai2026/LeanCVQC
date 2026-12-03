import Theorems.Lem_QSampVerif_BrickworkRouting
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_HonestSourceEvalBounds

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The adjacent swaps of an interval go from its first edge to its last
edge and back, using the last edge only once. -/
def brickworkSwapPositions (start distance : ℕ) : List ℕ :=
  ((List.range distance).map (start+·)) ++ ((List.range (distance-1)).map (start+·)).reverse

theorem brickworkSwapPositions_succ_succ (start d : ℕ) :
    brickworkSwapPositions start (d+2) = [start] ++ brickworkSwapPositions (start+1) (d+1) ++ [start] := by
  rw [brickworkSwapPositions,brickworkSwapPositions]
  rw [List.range_succ_eq_map (n := d+1),show d+2-1 = d+1 by omega,List.range_succ_eq_map (n := d)]
  simp only [List.map_cons,List.map_map,List.reverse_cons,List.cons_append,List.nil_append,List.append_assoc,
    Function.comp_def,Nat.succ_eq_add_one,Nat.add_right_comm,Nat.add_assoc,Nat.add_zero,Nat.add_sub_cancel]

/-- Record each adjacent CNOT by its upper row and whether the control is
on the upper row. The other native gates have a separate encoding. -/
def brickworkCnotPosition {n : ℕ} : Instr n → ℕ × Bool
  | .cnot i j _ => (min i.val j.val,decide (i.val < j.val))
  | _ => (0,false)

def brickworkAdjacentSwapTokens (upper : ℕ) : List (ℕ × Bool) :=
  [(upper,true),(upper,false),(upper,true)]

/-- The list of addressed CNOT tiles exactly follows the literal native
swap interval, including the middle transposition. -/
theorem brickworkSwapInterval_tokens {n : ℕ} (start distance : ℕ) (h : start + distance < n) :
    (brickworkSwapInterval start distance h).map brickworkCnotPosition =
      (brickworkSwapPositions start distance).flatMap brickworkAdjacentSwapTokens := by
  have hSwap (j : ℕ) (hj : j+1 < n) :
      (brickworkSwap (⟨j,by omega⟩ : Fin n) ⟨j+1,hj⟩ (by
          intro h; have hv := congrArg Fin.val h; change j = j+1 at hv; omega)).map brickworkCnotPosition =
        brickworkAdjacentSwapTokens j := by
    simp [brickworkSwap,brickworkCnotPosition,brickworkAdjacentSwapTokens]
  induction distance using Nat.strong_induction_on generalizing start with
  | h distance ih =>
    cases distance with
    | zero => rw [brickworkSwapInterval]; rfl
    | succ distance =>
      cases distance with
      | zero =>
        rw [brickworkSwapInterval,hSwap]
        simp [brickworkSwapPositions,List.range_succ]
      | succ d =>
        rw [brickworkSwapInterval,brickworkSwapPositions_succ_succ]
        simp only [List.map_append,List.flatMap_append,List.flatMap_singleton]
        rw [hSwap,ih (d+1) (by omega) (start+1) (by omega) hSwap]

def brickworkCnotTokenCode (token : ℕ × Bool) : Str := tup [unary token.1,[token.2]]

private theorem brickworkSwapEdgeCode_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ i : ℕ,
      f (unary i) = tup ((brickworkAdjacentSwapTokens i).map brickworkCnotTokenCode) := by
  let high := StringTransducers.rewriteBits [] (selfDelim [true]) (fun b => [b])
  let low := StringTransducers.rewriteBits [] (selfDelim [false]) (fun b => [b])
  let f := fun w => tup [high (selfDelim w),low (selfDelim w),high (selfDelim w)]
  have hHigh : PolyTimeComputable (high ∘ selfDelim) :=
    (StringTransducers.rewriteBits_polytime ..).comp StringTransducers.selfDelim_polytime
  have hLow : PolyTimeComputable (low ∘ selfDelim) :=
    (StringTransducers.rewriteBits_polytime ..).comp StringTransducers.selfDelim_polytime
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [high ∘ selfDelim,low ∘ selfDelim,high ∘ selfDelim]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hHigh
    · exact hLow
    · exact hHigh
  refine ⟨f,hf,?_⟩
  intro i
  simp [f,high,low,StringTransducers.rewriteBits,brickworkAdjacentSwapTokens,brickworkCnotTokenCode,tup]

private theorem swapRows_reverse (start count : ℕ) :
    ((List.range count).map fun i => start+(count-1-i)) = ((List.range count).map (start+·)).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_map,List.getElem_reverse,List.getElem_map,List.getElem_range,List.getElem_range]
    simp only [List.length_map,List.length_range]

/-- Emit the nearest-row CNOTs of a native transposition from its public
interval. Each of the forward and return sweeps is a bounded unary loop. -/
theorem brickworkSwapIntervalTokens_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ start distance,
      f (tup [unary start,unary distance]) =
        tup (((brickworkSwapPositions start distance).flatMap brickworkAdjacentSwapTokens).map brickworkCnotTokenCode) := by
  obtain ⟨emit,hEmit,he⟩ := brickworkSwapEdgeCode_polytime
  obtain ⟨forward,hForward,hf⟩ := add (argument (0 : Fin 2)) (argument 1)
  obtain ⟨reverse,hReverse,hr⟩ := add (argument (0 : Fin 3))
    (sub (sub (argument 1) (constant 2)) (argument 2))
  obtain ⟨count,hCount,hc⟩ := sub (argument (1 : Fin 2)) (constant 1)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let ahead (w : Str) := emit (forward (tup [field 0 (field 0 w),field 1 w]))
  have hAhead : PolyTimeComputable ahead :=
    hEmit.comp (hForward.comp (((hField 0).comp (hField 0)).tup2 (hField 1)))
  let back (w : Str) := emit (reverse (tup [field 0 (field 0 w),field 1 (field 0 w),field 1 w]))
  have hBack : PolyTimeComputable back := by
    apply hEmit.comp
    apply hReverse.comp
    apply tuple_polytime [field 0 ∘ field 0,field 1 ∘ field 0,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (hField 0).comp (hField 0)
    · exact (hField 1).comp (hField 0)
    · exact hField 1
  obtain ⟨up,hUp,hu⟩ := NativeTemplateStream.indexedRows_polytime hAhead
  obtain ⟨down,hDown,hd⟩ := NativeTemplateStream.indexedRows_polytime hBack
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => up (tup [ident w,field 1 w]) ++ down (tup [ident w,count w]),
    (hUp.comp (hIdent.tup2 (hField 1))).append (hDown.comp (hIdent.tup2 hCount)),?_⟩
  intro start distance
  let w := tup [unary start,unary distance]
  have hw : ident w = w := by simp [ident,StringTransducers.rewriteBits]
  have hCountEq : count w = unary (distance-1) := hc ![start,distance]
  have hAheadEq (i : ℕ) :
      ahead (tup [w,unary i]) = tup ((brickworkAdjacentSwapTokens (start+i)).map brickworkCnotTokenCode) := by
    change emit (forward (tup [field 0 (field 0 (tup [w,unary i])),field 1 (tup [w,unary i])])) = _
    rw [show field 0 (tup [w,unary i]) = w from hF 0 ![w,unary i],
      show field 0 w = unary start from hF 0 ![unary start,unary distance],
      show field 1 (tup [w,unary i]) = unary i from hF 1 ![w,unary i]]
    rw [show forward (tup [unary start,unary i]) = unary (start+i) from hf ![start,i],he]
  have hBackEq (i : ℕ) :
      back (tup [w,unary i]) =
        tup ((brickworkAdjacentSwapTokens (start+(distance-1-1-i))).map brickworkCnotTokenCode) := by
    change emit (reverse (tup [field 0 (field 0 (tup [w,unary i])),
      field 1 (field 0 (tup [w,unary i])),field 1 (tup [w,unary i])])) = _
    rw [show field 0 (tup [w,unary i]) = w from hF 0 ![w,unary i],
      show field 0 w = unary start from hF 0 ![unary start,unary distance],
      show field 1 w = unary distance from hF 1 ![unary start,unary distance],
      show field 1 (tup [w,unary i]) = unary i from hF 1 ![w,unary i]]
    have hSub : distance-2-i = distance-1-1-i := by omega
    rw [show reverse (tup [unary start,unary distance,unary i]) = unary (start+(distance-2-i))
      from hr ![start,distance,i],he,hSub]
  change up (tup [ident w,field 1 w]) ++ down (tup [ident w,count w]) = _
  rw [hw,show field 1 w = unary distance from hF 1 ![unary start,unary distance],hCountEq,hu,hd]
  rw [List.flatMap_congr (fun i _ => hAheadEq i),List.flatMap_congr (fun i _ => hBackEq i)]
  simp only [brickworkSwapPositions,List.flatMap_append,List.map_append,tup,List.flatMap_append,
    List.flatMap_map]
  rw [← swapRows_reverse]
  simp only [List.flatMap_map,List.flatMap_assoc]

end QSampVerif
