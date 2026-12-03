import Theorems.Lem_QSampVerif_MBQCOutputRecords
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Replace one existing field of a framed list in polynomial time. The
output has the same number of fields, including when the new field is empty
or has a different length. -/
theorem framedListSet_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (items : List Str) (i : ℕ) (value : Str), i < items.length →
      f (tup [tup items,unary i,value]) = tup (items.set i value) := by
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  obtain ⟨count,hCount,hc⟩ := NativeProgramEncoding.count_rows_polytime
  obtain ⟨diff,hDiff,hd⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let before (w : Str) := slice (tup [tup [field 0 w,zero w],field 1 w])
  have hBefore : PolyTimeComputable before := hSlice.comp (((hField 0).tup2 hZero).tup2 (hField 1))
  let next := (fun w => true :: w) ∘ field 1
  have hNext : PolyTimeComputable next := (StringTransducers.prepend_polytime [true]).comp (hField 1)
  let rest (w : Str) := diff (tup [count (field 0 w),next w])
  have hRest : PolyTimeComputable rest := hDiff.comp ((hCount.comp (hField 0)).tup2 hNext)
  let after (w : Str) := slice (tup [tup [field 0 w,next w],rest w])
  have hAfter : PolyTimeComputable after := hSlice.comp (((hField 0).tup2 hNext).tup2 hRest)
  let middle := selfDelim ∘ field 2
  have hMiddle : PolyTimeComputable middle := StringTransducers.selfDelim_polytime.comp (hField 2)
  refine ⟨fun w => before w ++ middle w ++ after w,(hBefore.append hMiddle).append hAfter,?_⟩
  intro items i value hi
  let w := tup [tup items,unary i,value]
  have h0 : field 0 w = tup items := hF 0 ![tup items,unary i,value]
  have h1 : field 1 w = unary i := hF 1 ![tup items,unary i,value]
  have h2 : field 2 w = value := hF 2 ![tup items,unary i,value]
  have hi' : i+1 ≤ items.length := hi
  have hz : zero w = unary 0 := by simp [zero,unary,StringTransducers.rewriteBits]
  have hNext' : next w = unary (i+1) := by
    change true :: field 1 w = _
    rw [h1]
    rfl
  have hBefore' : before w = tup (items.take i) := by
    change slice (tup [tup [field 0 w,zero w],field 1 w]) = _
    rw [h0,h1,hz,hs items 0 i (by simpa only [Nat.zero_add] using hi.le),List.drop_zero]
  have hRest' : rest w = unary (items.length-(i+1)) := by
    change diff (tup [count (field 0 w),next w]) = _
    rw [h0,hNext',hc]
    exact hd ![items.length,i+1]
  have hAfter' : after w = tup (items.drop (i+1)) := by
    change slice (tup [tup [field 0 w,next w],rest w]) = _
    rw [h0,hNext',hRest',hs items (i+1) (items.length-(i+1)) (by omega)]
    rw [← List.length_drop,List.take_length]
  have hMiddle' : middle w = selfDelim value := congrArg selfDelim h2
  change before w ++ middle w ++ after w = _
  rw [hBefore',hMiddle',hAfter',List.set_eq_take_cons_drop value hi]
  simp only [tup,List.flatMap_append,List.flatMap_cons,List.append_assoc]

end QSampVerif
