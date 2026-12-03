import Theorems.Lem_QSampVerif_NativeDistillationNodePads
import Theorems.Lem_QSampVerif_NativeDistillationFeedback
import Theorems.Lem_QSampVerif_NativeTrapReportPermutation

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem rawBitSlice_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (bits : Str) start count, start+count ≤ bits.length →
      f (tup [bits,unary start,unary count]) = (bits.drop start).take count := by
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  let frame := StringTransducers.rewriteBits [] [] (fun b => selfDelim [b])
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [tup [frame (field 0 w),field 1 w],field 2 w]
  have hArgs : PolyTimeComputable args := (((hFrame.comp (hField 0)).tup2 (hField 1))).tup2 (hField 2)
  refine ⟨StringTransducers.unpackTuple ∘ slice ∘ args,
    StringTransducers.unpackTuple_polytime.comp (hSlice.comp hArgs),?_⟩
  intro bits start count hFit
  let w := tup [bits,unary start,unary count]
  let framed := bits.map (fun b => [b])
  have h0 : field 0 w = bits := hF 0 ![bits,unary start,unary count]
  have h1 : field 1 w = unary start := hF 1 ![bits,unary start,unary count]
  have h2 : field 2 w = unary count := hF 2 ![bits,unary start,unary count]
  have hFrame' : frame bits = tup framed := by
    simp only [frame,StringTransducers.rewriteBits,tup,framed,List.flatMap_map,List.nil_append,List.append_nil]
  change StringTransducers.unpackTuple (slice (tup [tup [frame (field 0 w),field 1 w],field 2 w])) = _
  rw [h0,h1,h2,hFrame',hs _ _ _ (by simpa only [framed,List.length_map] using hFit),StringTransducers.unpackTuple_tup,
    ← List.map_drop,← List.map_take]
  exact List.flatMap_singleton' _

private theorem distillationMaskDigit_polytime (axis : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (child : Fin 3) (column : Str), column.length = 8 →
      f (tup [unary child.val,column]) = [column.getD ((if axis then 5 else 1)+child.val) false] := by
  let read (w : Str) : Str := [w.getD ((if axis then 5 else 1)+2*(w.length-8)) false]
  obtain ⟨bits,hBits,hb⟩ := FiniteStateReadout.bounded_polytime 10 read
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => bits (pair 0 w ++ pair 1 w),hBits.comp ((hPair 0).append (hPair 1)),?_⟩
  intro child column hLen
  let w := tup [unary child.val,column]
  change bits (pair 0 w ++ pair 1 w) = _
  rw [show pair 0 w = unary child.val from hP 0 ![unary child.val,column],
    show pair 1 w = column from hP 1 ![unary child.val,column]]
  have hWidth : (unary child.val ++ column).length = child.val+8 := by simp [unary,hLen]
  rw [hb _ (by rw [hWidth]; have := child.isLt; omega)]
  change [(unary child.val ++ column).getD ((if axis then 5 else 1)+2*((unary child.val ++ column).length-8)) false] = _
  rw [hWidth,Nat.add_sub_cancel]
  let first := if axis then 5 else 1
  change [(unary child.val ++ column).getD (first+2*child.val) false] = [column.getD (first+child.val) false]
  have hOff : (unary child.val).length ≤ first+2*child.val := by simp [unary]; omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right hOff]
  have he : first+2*child.val-(unary child.val).length = first+child.val := by simp [unary]; omega
  rw [he]
  rfl

private theorem distillationMaskBlock_polytime (axis : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (columns : List Str) (start count : ℕ) (child : Fin 3),
      start+count ≤ columns.length → (∀ c ∈ columns, c.length = 8) →
      f (tup [tup columns,unary start,unary count,unary child.val]) =
        (((columns.drop start).take count).map (fun c => c.getD ((if axis then 5 else 1)+child.val) false)) := by
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  obtain ⟨digit,hDigit,hd⟩ := distillationMaskDigit_polytime axis
  obtain ⟨share,hShare,hb⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨read,hRead,hr⟩ := StackMachineComposition.TupleMap.map_polytime hDigit
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let subtable (w : Str) := slice (tup [tup [field 0 w,field 1 w],field 2 w])
  have hSubtable : PolyTimeComputable subtable := hSlice.comp (((hField 0).tup2 (hField 1)).tup2 (hField 2))
  refine ⟨fun w => read (share (selfDelim (field 3 w) ++ subtable w)),hRead.comp
    (hShare.comp ((StringTransducers.selfDelim_polytime.comp (hField 3)).append hSubtable)),?_⟩
  intro columns start count child hFit hAll
  let a : Fin 4 → Str := ![tup columns,unary start,unary count,unary child.val]
  let w := tup (List.ofFn a)
  let selected := (columns.drop start).take count
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hp : subtable w = tup selected := by
    change slice (tup [tup [field 0 w,field 1 w],field 2 w]) = _
    rw [hA 0,hA 1,hA 2]
    exact hs columns start count hFit
  change read (share (selfDelim (field 3 w) ++ subtable w)) = _
  rw [show field 3 w = unary child.val from hA 3,hp,hb,hr,List.flatMap_map]
  have hEmit (col : Str) (hc : col ∈ selected) :
      digit (tup [unary child.val,col]) = [col.getD ((if axis then 5 else 1)+child.val) false] :=
    hd child col (hAll col (List.mem_of_mem_drop (List.mem_of_mem_take hc)))
  rw [List.flatMap_congr hEmit]
  simpa only [List.flatMap_map,Function.comp_def] using
    List.flatMap_singleton' (selected.map fun c => c.getD ((if axis then 5 else 1)+child.val) false)

/-- Assemble the strict trap request for one consumed physical block.
The report interval is copy-major and the updated pad interval uses the
same logical block of that measured copy's original aligned columns. -/
theorem nativeDistillationReportRequest_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v rawFirst keyFirst (child : Fin 3) basis (perm raw : Str) (columns : List Str),
      rawFirst+3*7^v ≤ raw.length → keyFirst+3*7^v ≤ columns.length →
      (∀ c ∈ columns, c.length = 8) →
      f (tup [unary (7^v),unary rawFirst,unary keyFirst,unary child.val,unary basis,perm,raw,tup columns]) =
        tup [unary (7^v),unary basis,perm,(raw.drop rawFirst).take (3*7^v),
          tup [((columns.drop keyFirst).take (3*7^v)).map (fun c => c.getD (1+child.val) false),
            ((columns.drop keyFirst).take (3*7^v)).map (fun c => c.getD (5+child.val) false)]] := by
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  choose mask hMask hm using distillationMaskBlock_polytime
  obtain ⟨triple,hTriple,ht⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let width (w : Str) := triple (selfDelim (field 0 w))
  have hWidth : PolyTimeComputable width := hTriple.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let rawBlock (w : Str) := slice (tup [field 6 w,field 1 w,width w])
  have hRawBlock : PolyTimeComputable rawBlock := by
    apply hSlice.comp
    apply tuple_polytime [field 6,field 1,width]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 6
    · exact hField 1
    · exact hWidth
  let selected (w : Str) := tup [field 7 w,field 2 w,width w,field 3 w]
  have hSelected : PolyTimeComputable selected := by
    apply tuple_polytime [field 7,field 2,width,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 7
    · exact hField 2
    · exact hWidth
    · exact hField 3
  let keyBlock (w : Str) := tup [mask false (selected w),mask true (selected w)]
  have hKeyBlock : PolyTimeComputable keyBlock := ((hMask false).comp hSelected).tup2 ((hMask true).comp hSelected)
  refine ⟨fun w => tup [field 0 w,field 4 w,field 5 w,rawBlock w,keyBlock w],?_,?_⟩
  · apply tuple_polytime [field 0,field 4,field 5,rawBlock,keyBlock]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 4
    · exact hField 5
    · exact hRawBlock
    · exact hKeyBlock
  intro v rawFirst keyFirst child basis perm raw columns hRaw hCols hAll
  let a : Fin 8 → Str := ![unary (7^v),unary rawFirst,unary keyFirst,unary child.val,unary basis,perm,raw,tup columns]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hW : width w = unary (3*7^v) := by
    change triple (selfDelim (field 0 w)) = _
    rw [show field 0 w = unary (7^v) from hA 0]
    have hEnc : input (![7^v] : Fin 1 → ℕ) = selfDelim (unary (7^v)) := by simp [input,tup]
    rw [← hEnc]
    exact ht ![7^v]
  have hR : rawBlock w = (raw.drop rawFirst).take (3*7^v) := by
    change slice (tup [field 6 w,field 1 w,width w]) = _
    rw [hA 6,hA 1,hW]
    exact hs raw rawFirst _ hRaw
  have hSel : selected w = tup [tup columns,unary keyFirst,unary (3*7^v),unary child.val] := by
    change tup [field 7 w,field 2 w,width w,field 3 w] = _
    rw [hA 7,hA 2,hA 3,hW]
    rfl
  change tup [field 0 w,field 4 w,field 5 w,rawBlock w,
    tup [mask false (selected w),mask true (selected w)]] = _
  rw [hA 0,hA 4,hA 5,hR,hSel,hm false _ _ _ _ hCols hAll,hm true _ _ _ _ hCols hAll]
  rfl

end QSampVerif.Distillation
