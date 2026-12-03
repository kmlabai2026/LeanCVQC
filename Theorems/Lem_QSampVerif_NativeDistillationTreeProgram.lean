import Theorems.Lem_QSampVerif_NativeDistillationTreeOrder
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_UnaryCeilingPower
import Theorems.Lem_QSampVerif_UnaryVariableDivision
import Theorems.Lem_QSampVerif_HonestSourceEvalPacket

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def fourChildrenCode (width i : ℕ) : Str :=
  input (fun q : Fin 4 => 4*width*i+q.val*width)

private theorem fourChildrenCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ width i, f (tup [unary width,unary i]) = fourChildrenCode width i := by
  let values (q : Fin 4) (a : Fin 2 → ℕ) := 4*a 0*a 1+q.val*a 0
  have hValues (q : Fin 4) : HasProgram (values q) := add (mul (mul (constant 4) (argument 0)) (argument 1))
    (mul (constant q.val) (argument 0))
  obtain ⟨f,hf,h⟩ := repack_polytime values hValues
  refine ⟨f,hf,?_⟩
  intro width i
  exact h ![width,i]

private theorem fourValidLayerCount_program : HasProgram (fun a : Fin 3 → ℕ =>
    if a 1 < a 2 then 0 else if a 2 < a 1 then 0 else a 0/(4*a 1)) :=
  ifLt (argument 1) (argument 2) (constant 0) (ifLt (argument 2) (argument 1) (constant 0)
    (UnaryVariableDivision.div (argument 0) (mul (constant 4) (argument 1))))

private theorem fourDistillationLayerWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n width upper, f (tup [unary n,unary width,unary upper]) =
      if width = upper then tup ((List.range (n/(4*width))).map (fourChildrenCode width)) else [] := by
  obtain ⟨children,hChildren,hc⟩ := fourChildrenCode_polytime
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let emit (w : Str) := selfDelim (children (tup [field 1 w,field 3 w]))
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp
    (hChildren.comp ((hField 1).tup2 (hField 3)))
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedTupleRows_polytime hEmit fourValidLayerCount_program
  refine ⟨f,hf,?_⟩
  intro n width upper
  let a : Fin 3 → ℕ := ![n,width,upper]
  have hRow (i : ℕ) : emit (input (Fin.snoc a i)) = selfDelim (fourChildrenCode width i) := by
    let b : Fin 4 → ℕ := Fin.snoc a i
    let w := input b
    have hW : field 1 w = unary width := hF 1 (fun j => unary (b j))
    have hI : field 3 w = unary i := hF 3 (fun j => unary (b j))
    change selfDelim (children (tup [field 1 w,field 3 w])) = _
    rw [hW,hI,hc]
  change f (input a) = _
  rw [h]
  change (List.range (if width < upper then 0 else if upper < width then 0 else n/(4*width))).flatMap
    (fun i => emit (input (Fin.snoc a i))) = _
  by_cases he : width = upper
  · rw [he]
    simp only [lt_self_iff_false,if_false,if_true]
    rw [List.flatMap_congr (fun i _ => hRow i)]
    simp only [tup,List.flatMap_map,he]
  · have hn : (if width < upper then 0 else if upper < width then 0 else n/(4*width)) = 0 := by
      by_cases hlt : width < upper
      · exact if_pos hlt
      · rw [if_neg hlt,if_pos (show upper < width by omega)]
    rw [hn,if_neg he]
    rfl

/-- The active child width is a power of four and the layer contains at
least one parent. The increasing order puts the leaf layer first. -/
def basicTreeWidths (n : ℕ) : List ℕ :=
  ((List.range n).map (·+1)).filter (fun w => decide (4^Nat.clog 4 w = w ∧ 4*w ≤ n))

private theorem basicTreeWidths_eq (depth : ℕ) :
    basicTreeWidths (4^depth) = (List.finRange depth).map (fun i => 4^i.val) := by
  have hLeft : (basicTreeWidths (4^depth)).Pairwise (· < ·) := by
    unfold basicTreeWidths
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => Nat.add_lt_add_right h 1)
  have hRight : ((List.finRange depth).map (fun i => 4^i.val)).Pairwise (· < ·) := by
    have hd : (List.range depth).Pairwise (· < ·) := List.pairwise_lt_range
    rw [← TicketRows.finRange_values,List.pairwise_map] at hd
    rw [List.pairwise_map]
    exact hd.imp (fun h => Nat.pow_lt_pow_right (by decide : 1 < 4) h)
  apply List.Pairwise.eq_of_mem_iff hLeft hRight
  intro w
  constructor
  · intro hw
    have h := (List.mem_filter.mp hw).2
    obtain ⟨hp,hBound⟩ := of_decide_eq_true h
    have hExponent : Nat.clog 4 w < depth := by
      have hl : 4^(Nat.clog 4 w+1) ≤ 4^depth := by rw [pow_succ',hp]; exact hBound
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp hl
    exact List.mem_map.mpr ⟨⟨Nat.clog 4 w,hExponent⟩,List.mem_finRange _,hp⟩
  · intro hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    have hUpper : 4*4^i.val ≤ 4^depth := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) i.isLt
    have hWidth : 4^i.val ≤ 4^depth := le_trans (by omega) hUpper
    refine List.mem_filter.mpr ⟨?_,?_⟩
    · have hPos : 0 < 4^i.val := Nat.pow_pos (by decide)
      exact List.mem_map.mpr ⟨4^i.val-1,List.mem_range.mpr (by omega),Nat.sub_add_cancel hPos⟩
    · exact decide_eq_true ⟨by rw [Nat.clog_pow 4 i.val (by decide)],hUpper⟩

private theorem compiledTreeWidths_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n, f (unary n) = (basicTreeWidths n).flatMap (fun w => tup ((List.range (n/(4*w))).map (fourChildrenCode w))) := by
  obtain ⟨layer,hLayer,hl⟩ := fourDistillationLayerWord_polytime
  obtain ⟨power,hPower,hp⟩ := UnaryCeilingPower.polytime 4 4 1 (by decide) (by decide) (by decide)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let w := inc ∘ field 1
  have hW : PolyTimeComputable w := hInc.comp (hField 1)
  let args (s : Str) := tup [field 0 s,w s,power (w s)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,w,power ∘ w]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hW
    · exact hPower.comp hW
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime (hLayer.comp hArgs)
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun s => loop (tup [ident s,ident s]),hLoop.comp (hIdent.tup2 hIdent),?_⟩
  intro n
  have hId : ident (unary n) = unary n := by simp [ident,StringTransducers.rewriteBits]
  change loop (tup [ident (unary n),ident (unary n)]) = _
  rw [hId,h]
  change (List.range n).flatMap (fun i => layer (args (tup [unary n,unary i]))) = _
  have hRow (i : ℕ) : layer (args (tup [unary n,unary i])) =
      if i+1 = 4^Nat.clog 4 (i+1) then tup ((List.range (n/(4*(i+1)))).map (fourChildrenCode (i+1))) else [] := by
    let s := tup [unary n,unary i]
    have hW' : w s = unary (i+1) := by
      change inc (field 1 s) = _
      rw [show field 1 s = unary i from hF 1 ![unary n,unary i]]
      simp [inc,StringTransducers.rewriteBits,unary,List.replicate_succ]
    change layer (tup [field 0 s,w s,power (w s)]) = _
    rw [show field 0 s = unary n from hF 0 ![unary n,unary i],hW',hp,hl]
  rw [List.flatMap_congr (fun i _ => hRow i)]
  let code (w : ℕ) := tup ((List.range (n/(4*w))).map (fourChildrenCode w))
  have hSeq (is : List ℕ) :
      is.flatMap (fun i => if i+1 = 4^Nat.clog 4 (i+1) then code (i+1) else []) =
        ((is.map (·+1)).filter (fun w => decide (4^Nat.clog 4 w = w ∧ 4*w ≤ n))).flatMap code := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,ih,List.map_cons,List.filter_cons]
      by_cases he : i+1 = 4^Nat.clog 4 (i+1)
      · by_cases hSize : 4*(i+1) ≤ n
        · have hTest : decide (4^Nat.clog 4 (i+1) = i+1 ∧ 4*(i+1) ≤ n) = true :=
            decide_eq_true ⟨he.symm,hSize⟩
          simp only [if_pos he,if_pos hTest,List.flatMap_cons]
        · have hZero : n/(4*(i+1)) = 0 := Nat.div_eq_of_lt (not_le.mp hSize)
          have hCode : code (i+1) = [] := by simp [code,hZero,tup]
          have hTest : ¬ decide (4^Nat.clog 4 (i+1) = i+1 ∧ 4*(i+1) ≤ n) = true :=
            fun h => hSize (of_decide_eq_true h).2
          simp only [if_pos he,hCode,List.nil_append,if_neg hTest]
      · have hTest : ¬ decide (4^Nat.clog 4 (i+1) = i+1 ∧ 4*(i+1) ≤ n) = true :=
          fun h => he (of_decide_eq_true h).1.symm
        simp only [if_neg he,List.nil_append,if_neg hTest]
  exact hSeq (List.range n)

/-- The complete address schedule of a four-to-one tree is generated in
polynomial time from its unary leaf count. Each row lists its four
current child registers as indices into the selected leaf bank. -/
theorem fourTreeNodeOrder_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth, f (unary (4^depth)) = tup ((fourTreeNodeOrder depth).map fun node =>
      input (fun j : Fin 4 => (node.childLeaf j).val)) := by
  obtain ⟨f,hf,h⟩ := compiledTreeWidths_polytime
  refine ⟨f,hf,?_⟩
  intro depth
  rw [h,basicTreeWidths_eq,List.flatMap_map]
  simp only [fourTreeNodeOrder,tup,List.flatMap_map,List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  have hCount : 4^depth / (4*4^i.val) = 4^(depth-(i.val+1)) := by
    have hProd : 4^(depth-(i.val+1))*(4*4^i.val) = 4^depth := by
      rw [← pow_succ',← pow_add,Nat.sub_add_cancel i.isLt]
    rw [← hProd,Nat.mul_div_cancel _ (by positivity)]
  rw [hCount,← TicketRows.finRange_values,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  apply congrArg selfDelim
  apply congrArg input
  funext q
  change 4*4^i.val*j.val+q.val*4^i.val = j.val*4^(i.val+1)+q.val*4^i.val
  rw [pow_succ']
  ac_rfl

end QSampVerif.Distillation
