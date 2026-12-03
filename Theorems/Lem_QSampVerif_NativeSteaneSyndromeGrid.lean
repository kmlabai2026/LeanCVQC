import Theorems.Lem_QSampVerif_NativeSteaneSyndromeNode
import Theorems.Lem_QSampVerif_UnaryCeilingPower
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open Classical

/-- Every complete seven-child block of a power-of-seven width is a node
of the decoder's syndrome grid. -/
def syndromeGridActive (n width i : ℕ) : Prop :=
  7^Nat.clog 7 width = width ∧ 7*width*(i+1) ≤ n

noncomputable def syndromeGridBit (raw : Str) (start n width i : ℕ) : Bool :=
  if syndromeGridActive n width i then
    decide (syndromeNodeWord raw (start+7*width*i) width ∈ binDual checkSpace)
  else true

private theorem chooseSyndromeNode_program : HasProgram (fun a : Fin 4 → ℕ =>
    if a 0 < a 1 then 0 else if a 1 < a 0 then 0 else if a 2 < 7*a 0*(a 3+1) then 0 else 1) :=
  ifLt (argument 0) (argument 1) (constant 0)
    (ifLt (argument 1) (argument 0) (constant 0)
      (ifLt (argument 2) (mul (mul (constant 7) (argument 0)) (add (argument 3) (constant 1))) (constant 0) (constant 1)))

private theorem chooseSyndromeNode_correct (n width i : ℕ) :
    (if width < 7^Nat.clog 7 width then 0 else if 7^Nat.clog 7 width < width then 0
      else if n < 7*width*(i+1) then 0 else 1) = (if syndromeGridActive n width i then 1 else 0) := by
  unfold syndromeGridActive
  by_cases h : 7^Nat.clog 7 width = width
  · simp only [h,lt_self_iff_false,if_false,true_and]
    split <;> split <;> omega
  · by_cases hLt : width < 7^Nat.clog 7 width
    · simp [h,hLt]
    · have hGt : 7^Nat.clog 7 width < width := by omega
      simp [h,hLt,hGt]

private theorem syndromeGridBit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (raw : Str) (start n width i : ℕ),
    f (tup [tup [raw,unary start,unary n,unary width],unary i]) = [syndromeGridBit raw start n width i] := by
  obtain ⟨node,hNode,hn⟩ := syndromeNodeCheck_polytime
  obtain ⟨power,hPower,hp⟩ := UnaryCeilingPower.polytime 7 7 1 (by decide) (by decide) (by decide)
  obtain ⟨chooseNode,hChooseNode,hChoose⟩ := chooseSyndromeNode_program
  obtain ⟨position,hPosition,ha⟩ := add (argument (0 : Fin 3)) (mul (mul (constant 7) (argument 1)) (argument 2))
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let item (j : Fin 4) := field j ∘ outer 0
  have hItem (j : Fin 4) : PolyTimeComputable (item j) := (hField j).comp (hOuter 0)
  let activeArgs (w : Str) := tup [item 3 w,power (item 3 w),item 2 w,outer 1 w]
  have hActiveArgs : PolyTimeComputable activeArgs := by
    apply tuple_polytime [item 3,power ∘ item 3,item 2,outer 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hItem 3
    · exact hPower.comp (hItem 3)
    · exact hItem 2
    · exact hOuter 1
  let atPos (w : Str) := tup [item 1 w,item 3 w,outer 1 w]
  have hAtPos : PolyTimeComputable atPos := by
    apply tuple_polytime [item 1,item 3,outer 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hItem 1
    · exact hItem 3
    · exact hOuter 1
  let nodeArgs (w : Str) := tup [item 0 w,position (atPos w),item 3 w]
  have hNodeArgs : PolyTimeComputable nodeArgs := by
    apply tuple_polytime [item 0,position ∘ atPos,item 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hItem 0
    · exact hPosition.comp hAtPos
    · exact hItem 3
  let yes := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hYes : PolyTimeComputable yes := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => pick (tup [chooseNode (activeArgs w),tup [yes w,node (nodeArgs w)]]),
    hPick.comp ((hChooseNode.comp hActiveArgs).tup2 (hYes.tup2 (hNode.comp hNodeArgs))),?_⟩
  intro raw start n width i
  let a : Fin 4 → Str := ![raw,unary start,unary n,unary width]
  let head := tup (List.ofFn a)
  let w := tup [head,unary i]
  have h0 : outer 0 w = head := hO 0 ![head,unary i]
  have h1 : outer 1 w = unary i := hO 1 ![head,unary i]
  have hA (j : Fin 4) : item j w = a j := by
    change field j (outer 0 w) = _
    rw [h0]
    exact hF j a
  have hWidth : item 3 w = unary width := hA 3
  have hBranch : chooseNode (activeArgs w) = unary (if syndromeGridActive n width i then 1 else 0) := by
    change chooseNode (tup [item 3 w,power (item 3 w),item 2 w,outer 1 w]) = _
    rw [hWidth,show item 2 w = unary n from hA 2,h1,hp]
    exact (hChoose ![width,7^Nat.clog 7 width,n,i]).trans (congrArg unary (chooseSyndromeNode_correct n width i))
  have hPos : position (atPos w) = unary (start+7*width*i) := by
    change position (tup [item 1 w,item 3 w,outer 1 w]) = _
    rw [show item 1 w = unary start from hA 1,hWidth,h1]
    exact ha ![start,width,i]
  have hNodeEq : node (nodeArgs w) = [decide (syndromeNodeWord raw (start+7*width*i) width ∈ binDual checkSpace)] := by
    change node (tup [item 0 w,position (atPos w),item 3 w]) = _
    rw [show item 0 w = raw from hA 0,hPos,hWidth,hn]
  have hYesEq : yes w = [true] := by
    have h : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [yes,StringTransducers.rewriteBits,h,List.append_nil]
  change pick (tup [chooseNode (activeArgs w),tup [yes w,node (nodeArgs w)]]) = _
  rw [hBranch,hYesEq,hNodeEq]
  by_cases hActive : syndromeGridActive n width i
  · rw [if_pos hActive,hk _ 1 (by change 1 < 2; decide),syndromeGridBit,if_pos hActive]
    rfl
  · rw [if_neg hActive,hk _ 0 (by change 0 < 2; decide),syndromeGridBit,if_neg hActive]
    rfl

private theorem syndromeGridWidth_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (raw : Str) (start n width : ℕ),
    f (tup [raw,unary start,unary n,unary width]) = (List.range n).map (syndromeGridBit raw start n width) := by
  obtain ⟨cell,hCell,hc⟩ := syndromeGridBit_polytime
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hCell
  obtain ⟨count,hCount,hn⟩ := tupField_polytime (2 : Fin 4)
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,count w]),hLoop.comp (hIdent.tup2 hCount),?_⟩
  intro raw start n width
  let w := tup [raw,unary start,unary n,unary width]
  change loop (tup [ident w,count w]) = _
  rw [show ident w = w by simp [ident,StringTransducers.rewriteBits],show count w = unary n from hn ![raw,unary start,unary n,unary width],h]
  rw [List.flatMap_congr (fun i _ => hc raw start n width i),← List.map_eq_flatMap]

/-- Enumerate all candidate nodes using the measured word's public unary
width. The live positions are precisely the full power-of-seven checks. -/
theorem syndromeGrid_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (raw : Str) (start n : ℕ),
    f (tup [raw,unary start,unary n]) =
      (List.range n).flatMap (fun w => (List.range n).map (syndromeGridBit raw start n (w+1))) := by
  obtain ⟨column,hColumn,hc⟩ := syndromeGridWidth_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let item (j : Fin 3) := field j ∘ outer 0
  have hItem (j : Fin 3) : PolyTimeComputable (item j) := (hField j).comp (hOuter 0)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let args (w : Str) := tup [item 0 w,item 1 w,item 2 w,inc (outer 1 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [item 0,item 1,item 2,inc ∘ outer 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hItem 0
    · exact hItem 1
    · exact hItem 2
    · exact hInc.comp (hOuter 1)
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime (hColumn.comp hArgs)
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,field 2 w]),hLoop.comp (hIdent.tup2 (hField 2)),?_⟩
  intro raw start n
  let a : Fin 3 → Str := ![raw,unary start,unary n]
  let input := tup (List.ofFn a)
  change loop (tup [ident input,field 2 input]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],show field 2 input = unary n from hF 2 a,h]
  apply List.flatMap_congr
  intro i _
  let w := tup [input,unary i]
  have hA (j : Fin 3) : item j w = a j := by
    change field j (outer 0 w) = _
    rw [show outer 0 w = input from hO 0 ![input,unary i]]
    exact hF j a
  have hIncEq : inc (outer 1 w) = unary (i+1) := by
    rw [show outer 1 w = unary i from hO 1 ![input,unary i]]
    simp [inc,unary,StringTransducers.rewriteBits,List.replicate_succ]
  change column (tup [item 0 w,item 1 w,item 2 w,inc (outer 1 w)]) = _
  rw [show item 0 w = raw from hA 0,show item 1 w = unary start from hA 1,show item 2 w = unary n from hA 2,hIncEq,hc]

end QSampVerif.Steane
