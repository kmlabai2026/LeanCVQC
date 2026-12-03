import Theorems.Lem_QSampVerif_FixedAdjacentPermutation
import Theorems.Lem_QSampVerif_UnaryTupleLookup
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_PriorityShuffleTape

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem rankTally (pivot : ℕ) (xs : List ℕ) :
    xs.flatMap (fun x => unary (if x < pivot then 1 else 0)) = unary (xs.filter fun x => decide (x < pivot)).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons,ih]
    by_cases h : a < pivot <;> simp [h,unary,List.replicate_succ]

private theorem countLaterRanks_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (ranks : List ℕ) (i : ℕ), i < ranks.length →
      f (tup [tup [tup (ranks.map unary),unary i,unary (ranks.getD i 0)],unary (ranks.length-(i+1))]) =
        unary ((ranks.drop (i+1)).filter fun x => decide (x < ranks.getD i 0)).length := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨offset,hOffset,ho⟩ := add (add (argument (0 : Fin 2)) (constant 1)) (argument 1)
  obtain ⟨less,hLess,hc⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  choose pair hPair hP using (fun k : Fin 2 => tupField_polytime k)
  choose field hField hF using (fun k : Fin 3 => tupField_polytime k)
  let header (k : Fin 3) := field k ∘ pair 0
  have hHeader (k : Fin 3) : PolyTimeComputable (header k) := (hField k).comp (hPair 0)
  let index (w : Str) := offset (tup [header 1 w,pair 1 w])
  have hIndex : PolyTimeComputable index := hOffset.comp ((hHeader 1).tup2 (hPair 1))
  let value (w : Str) := lookup (tup [index w,header 0 w])
  have hValue : PolyTimeComputable value := hLookup.comp (hIndex.tup2 (hHeader 0))
  let tally (w : Str) := less (tup [value w,header 2 w])
  have hTally : PolyTimeComputable tally := hLess.comp (hValue.tup2 (hHeader 2))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hTally
  refine ⟨f,hf,?_⟩
  intro ranks i hi
  let a : Fin 3 → Str := ![tup (ranks.map unary),unary i,unary (ranks.getD i 0)]
  let pack := tup (List.ofFn a)
  let tail := ranks.drop (i+1)
  let result (x : ℕ) := unary (if x < ranks.getD i 0 then 1 else 0)
  have hLen : tail.length = ranks.length-(i+1) := by simp [tail]
  have hBit (j : ℕ) (hj : j < tail.length) : tally (tup [pack,unary j]) = result (tail.getD j 0) := by
    let w := tup [pack,unary j]
    have hH (k : Fin 3) : header k w = a k := by
      change field k (pair 0 w) = _
      rw [show pair 0 w = pack from hP 0 ![pack,unary j]]
      exact hF k a
    have hAt : index w = unary (i+1+j) := by
      dsimp only [index]
      rw [hH 1,show pair 1 w = unary j from hP 1 ![pack,unary j]]
      exact ho ![i,j]
    have hij : i+1+j < ranks.length := by omega
    have hMap : i+1+j < (ranks.map unary).length := by simpa only [List.length_map] using hij
    have hVal : value w = unary (tail.getD j 0) := by
      dsimp only [value]
      rw [hAt,show header 0 w = tup (ranks.map unary) from hH 0,hl _ _ hMap,List.getElem_map,List.getD_eq_getElem _ _ hj]
      change unary ranks[i+1+j] = unary (ranks.drop (i+1))[j]
      rw [List.getElem_drop]
    change less (tup [value w,header 2 w]) = _
    rw [hVal,hH 2]
    exact hc ![tail.getD j 0,ranks.getD i 0]
  change f (tup [pack,unary (ranks.length-(i+1))]) = _
  rw [← hLen,hs,List.flatMap_congr (fun j hj => hBit j (List.mem_range.mp hj))]
  have hTail : (List.range tail.length).map (fun j => tail.getD j 0) = tail := by
    apply List.ext_getElem
    · simp
    · intro j _ hj
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hj]
  rw [← List.flatMap_map,hTail,rankTally]

private theorem adjacentMaskPass_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (ranks : List ℕ) (i : ℕ), i < ranks.length →
      f (tup [tup (ranks.map unary),unary ranks.length,unary i]) = fixedAdjacentMaskPass ranks i := by
  obtain ⟨count,hCount,hc⟩ := countLaterRanks_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨after,hAfter,ha⟩ := sub (sub (argument (0 : Fin 2)) (argument 1)) (constant 1)
  obtain ⟨subCounts,hSubCounts,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun k : Fin 3 => tupField_polytime k)
  let pivot (w : Str) := lookup (tup [field 2 w,field 0 w])
  have hPivot : PolyTimeComputable pivot := hLookup.comp ((hField 2).tup2 (hField 0))
  let room (w : Str) := after (tup [field 1 w,field 2 w])
  have hRoom : PolyTimeComputable room := hAfter.comp ((hField 1).tup2 (hField 2))
  let header (w : Str) := tup [field 0 w,field 2 w,pivot w]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [field 0,field 2,pivot]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 0
    · exact hField 2
    · exact hPivot
  let used (w : Str) := count (tup [header w,room w])
  have hUsed : PolyTimeComputable used := hCount.comp (hHeader.tup2 hRoom)
  let remaining (w : Str) := subCounts (tup [room w,used w])
  have hRemaining : PolyTimeComputable remaining := hSubCounts.comp (hRoom.tup2 hUsed)
  let falseBits := StringTransducers.rewriteBits [] [] (fun _ => [false])
  have hFalse : PolyTimeComputable falseBits := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => used w ++ falseBits (remaining w),hUsed.append (hFalse.comp hRemaining),?_⟩
  intro ranks i hi
  let a : Fin 3 → Str := ![tup (ranks.map unary),unary ranks.length,unary i]
  let w := tup (List.ofFn a)
  let left := ((ranks.drop (i+1)).filter fun x => decide (x < ranks.getD i 0)).length
  have hA (k : Fin 3) : field k w = a k := hF k a
  have hPivotEq : pivot w = unary (ranks.getD i 0) := by
    dsimp only [pivot]
    rw [hA 2,hA 0]
    change lookup (tup [unary i,tup (ranks.map unary)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using hi),List.getElem_map,List.getD_eq_getElem _ _ hi]
  have hRoomEq : room w = unary (ranks.length-(i+1)) := by
    dsimp only [room]
    rw [hA 1,hA 2,show ranks.length-(i+1) = ranks.length-i-1 by omega]
    exact ha ![ranks.length,i]
  have hUsedEq : used w = unary left := by
    dsimp only [used,header]
    rw [hA 0,hA 2,hPivotEq,hRoomEq]
    exact hc ranks i hi
  have hRemainEq : remaining w = unary (ranks.length-(i+1)-left) := by
    dsimp only [remaining]
    rw [hRoomEq,hUsedEq]
    exact hs ![ranks.length-(i+1),left]
  have hBits (length : ℕ) : falseBits (unary length) = List.replicate length false := by
    simp only [falseBits,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil]
    induction length with
    | zero => rfl
    | succ len ih =>
      rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.singleton_append]
      exact congrArg (false::·) ih
  change used w ++ falseBits (remaining w) = _
  rw [hUsedEq,hRemainEq,hBits]
  simp only [fixedAdjacentMaskPass,List.length_drop,left,unary]

/-- Compute the secret enable bits for the fixed neighboring SWAP
schedule in polynomial time from the permutation's unary rank table. -/
theorem fixedAdjacentMaskWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ranks : List ℕ, f (tup [tup (ranks.map unary),unary ranks.length]) = fixedAdjacentMaskWord ranks := by
  obtain ⟨pass,hPass,hp⟩ := adjacentMaskPass_polytime
  obtain ⟨back,hBack,hb⟩ := sub (sub (argument (0 : Fin 2)) (constant 1)) (argument 1)
  choose field hField hF using (fun k : Fin 2 => tupField_polytime k)
  let words := field 0 ∘ field 0
  let size := field 1 ∘ field 0
  have hWords : PolyTimeComputable words := (hField 0).comp (hField 0)
  have hSize : PolyTimeComputable size := (hField 1).comp (hField 0)
  let pos (w : Str) := back (tup [size w,field 1 w])
  have hPos : PolyTimeComputable pos := hBack.comp (hSize.tup2 (hField 1))
  let packet (w : Str) := tup [words w,size w,pos w]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [words,size,pos]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hWords
    · exact hSize
    · exact hPos
  obtain ⟨stream,hStream,hs⟩ := NativeTemplateStream.indexedRows_polytime (hPass.comp hPacket)
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => stream (tup [identity w,field 1 w]),hStream.comp (hIdentity.tup2 (hField 1)),?_⟩
  intro ranks
  let fields := tup (ranks.map unary)
  let n := ranks.length
  let w := tup [fields,unary n]
  have hId : identity w = w := by simp [identity,StringTransducers.rewriteBits]
  have hCount : field 1 w = unary n := hF 1 ![fields,unary n]
  have hStep (i : ℕ) (hi : i < n) : pass (packet (tup [w,unary i])) = fixedAdjacentMaskPass ranks (n-1-i) := by
    let u := tup [w,unary i]
    have hU : field 0 u = w := hF 0 ![w,unary i]
    have hW : words u = fields := by
      change field 0 (field 0 u) = _
      rw [hU]
      exact hF 0 ![fields,unary n]
    have hN : size u = unary n := by
      change field 1 (field 0 u) = _
      rw [hU,hCount]
    have hIndex : pos u = unary (n-1-i) := by
      dsimp only [pos]
      rw [hN,show field 1 u = unary i from hF 1 ![w,unary i]]
      exact hb ![n,i]
    change pass (tup [words u,size u,pos u]) = _
    rw [hW,hN,hIndex]
    exact hp ranks (n-1-i) (by change n-1-i < n; omega)
  change stream (tup [identity w,field 1 w]) = _
  rw [hId,hCount,hs]
  change (List.range n).flatMap (fun i => pass (packet (tup [w,unary i]))) = _
  rw [List.flatMap_congr (fun i hi => hStep i (List.mem_range.mp hi))]
  have hReverse : (List.range n).map (fun i => n-1-i) = (List.range n).reverse := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_reverse,List.length_range]
  rw [← List.flatMap_map,hReverse]
  rfl

private theorem fixedAdjacentSwitches_map_of_lt {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : ∀ a b, f a < f b ↔ a < b) (xs : List α) :
    fixedAdjacentSwitches (xs.map f) = fixedAdjacentSwitches xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,fixedAdjacentSwitches,ih,List.length_map,List.filter_map,Function.comp_def,hf]

open QAlgorithms in
/-- Compile the exact enable bits for the secret permutation induced by
the fair tape. The same positions apply for every input tape. -/
theorem fixedAdjacentSwitchMaskFromTape_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n width : ℕ) (bits : Qubits (n*width)),
      let π := priorityOrder (priorityTapeEquiv n width bits)
      f (tup [tup [List.ofFn bits,unary 0,unary width],unary n]) =
        (fixedAdjacentSwitches (List.ofFn π)).map Prod.snd := by
  obtain ⟨shuffle,hShuffle,hs⟩ := priorityShuffleFromTape_polytime
  obtain ⟨mask,hMask,hm⟩ := fixedAdjacentMaskWord_polytime
  obtain ⟨size,hSize,hd⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => mask (tup [shuffle w,size w]),hMask.comp (hShuffle.tup2 hSize),?_⟩
  intro n width bits π
  let header := tup [List.ofFn bits,unary 0,unary width]
  let w := tup [header,unary n]
  let ranks := (List.ofFn π).map Fin.val
  have hW : tup [shuffle w,size w] = tup [tup (ranks.map unary),unary ranks.length] := by
    rw [show size w = unary n from hd ![header,unary n],hs n width bits]
    simp only [ranks,List.length_ofFn,List.map_ofFn,Function.comp_def]
    rfl
  change mask (tup [shuffle w,size w]) = _
  rw [hW,hm,fixedAdjacentMaskWord_eq]
  rw [fixedAdjacentSwitches_map_of_lt Fin.val (fun _ _ => Iff.rfl) (List.ofFn π)]

end QSampVerif
