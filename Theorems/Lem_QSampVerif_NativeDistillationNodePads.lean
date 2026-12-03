import Theorems.Lem_QSampVerif_NativeDistillationKeyColumn

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The two first child addresses differ by the common subtree width. -/
theorem FourTreeNode.childLeaf_stride {depth : ℕ} (node : FourTreeNode depth) :
    (node.childLeaf 1).val-(node.childLeaf 0).val = 4^node.1.val := by
  change node.2.val*4^(node.1.val+1)+1*4^node.1.val-(node.2.val*4^(node.1.val+1)+0*4^node.1.val) = _
  simp

/-- Each child subtree fills exactly its interval in the original bank. -/
theorem FourTreeNode.childLeaf_interval {depth : ℕ} (node : FourTreeNode depth) (j : Fin 4) :
    (node.childLeaf j).val+4^node.1.val ≤ 4^depth := by
  change node.2.val*4^(node.1.val+1)+j.val*4^node.1.val+4^node.1.val ≤ 4^depth
  have h0 : (j.val+1)*4^node.1.val ≤ 4^(node.1.val+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ j.isLt
  have hn : (node.2.val+1)*4^(node.1.val+1) ≤ 4^depth := by
    have h := Nat.mul_le_mul_right (4^(node.1.val+1)) node.2.isLt
    rwa [← pow_add,Nat.sub_add_cancel node.1.isLt] at h
  rw [Nat.succ_mul] at h0 hn
  omega

private def packPadColumn (row : Str) : Str :=
  row.getD 0 false :: ((List.ofFn fun j : Fin 4 => row.getD (1+2*j.val) false) ++
    List.ofFn fun j : Fin 4 => row.getD (2+2*j.val) false)

private theorem packPadColumn_eq (b : Bool) (x z : Fin 4 → ZMod 2) :
    packPadColumn (b :: (List.ofFn fun j => [decide (x j = 1),decide (z j = 1)]).flatten) =
      distillationPadColumn b x z := by
  unfold packPadColumn distillationPadColumn wordStr
  congr 1

private theorem nodePadColumn_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool) (bank : List (Str × List Str)) (i : Fin n),
      4^depth ≤ bank.length →
      (∀ leaf ∈ bank, n ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      let key := node.replayedKeys pattern (terminalDistillationLeaves bank)
      f (tup [input (fun j : Fin 4 => (node.childLeaf j).val),unary i.val,distillationKeyRecords bank,[pattern i]]) =
        distillationPadColumn (pattern i) (fun j => (key j).1 i) (fun j => (key j).2 i) := by
  obtain ⟨read,hRead,hr⟩ := nativeDistillationReplayKeyColumn_polytime
  obtain ⟨diff,hDiff,hd⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨pack,hPack,hp⟩ := FiniteStateReadout.bounded_polytime 9 packPadColumn
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let address (j : Fin 4) := field j ∘ field 0
  have hAddr (j : Fin 4) : PolyTimeComputable (address j) := (hField j).comp (hField 0)
  let width (w : Str) := diff (tup [address 1 w,address 0 w])
  have hWidth : PolyTimeComputable width := hDiff.comp ((hAddr 1).tup2 (hAddr 0))
  let args (j : Fin 4) (w : Str) := tup [address j w,width w,field 1 w,field 2 w,field 3 w]
  have hArgs (j : Fin 4) : PolyTimeComputable (args j) := by
    apply tuple_polytime [address j,width,field 1,field 2,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hAddr j
    · exact hWidth
    · exact hField 1
    · exact hField 2
    · exact hField 3
  let digits (j : Fin 4) := read ∘ args j
  have hDigits (j : Fin 4) : PolyTimeComputable (digits j) := hRead.comp (hArgs j)
  let bytes (w : Str) := field 3 w ++ digits 0 w ++ digits 1 w ++ digits 2 w ++ digits 3 w
  have hBytes : PolyTimeComputable bytes := ((((hField 3).append (hDigits 0)).append (hDigits 1)).append (hDigits 2)).append (hDigits 3)
  refine ⟨pack ∘ bytes,hPack.comp hBytes,?_⟩
  intro depth n node pattern bank i hFit hRows hSmall key
  let childs (j : Fin 4) := unary (node.childLeaf j).val
  let query := tup (List.ofFn childs)
  let a : Fin 4 → Str := ![query,unary i.val,distillationKeyRecords bank,[pattern i]]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hAddr' (j : Fin 4) : address j w = childs j := (congrArg (field j) (hA 0)).trans (hF j childs)
  have hWidth' : width w = unary (4^node.1.val) := by
    change diff (tup [address 1 w,address 0 w]) = _
    rw [hAddr' 1,hAddr' 0]
    change diff (input (![(node.childLeaf 1).val,(node.childLeaf 0).val] : Fin 2 → ℕ)) = _
    have h := hd ![(node.childLeaf 1).val,(node.childLeaf 0).val]
    change _ = unary ((node.childLeaf 1).val-(node.childLeaf 0).val) at h
    rw [h,node.childLeaf_stride]
  let result (j : Fin 4) := [decide ((key j).1 i = 1),decide ((key j).2 i = 1)]
  have hDigit (j : Fin 4) : digits j w = result j := by
    change read (tup [address j w,width w,field 1 w,field 2 w,field 3 w]) = _
    rw [hAddr' j,hWidth',hA 1,hA 2,hA 3]
    exact hr pattern bank (node.childLeaf j).val node.1.val i ((node.childLeaf_interval j).trans hFit) hRows hSmall
  have hBytes' : bytes w = pattern i :: (List.ofFn result).flatten := by
    change field 3 w ++ digits 0 w ++ digits 1 w ++ digits 2 w ++ digits 3 w = _
    rw [show field 3 w = [pattern i] from hA 3,hDigit 0,hDigit 1,hDigit 2,hDigit 3]
    simp [List.ofFn_succ,result]
  have hLen : (bytes w).length ≤ 9 := by
    simp [hBytes',List.ofFn_succ,result]
  change pack (bytes w) = _
  rw [hp _ hLen,hBytes']
  exact packPadColumn_eq (pattern i) _ _

/-- Compute all input pad columns of an actual native node from the ordered
terminal records and the same child index row as the circuit compiler. -/
theorem nativeDistillationNodePads_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool) (bank : List (Str × List Str)),
      4^depth ≤ bank.length →
      (∀ leaf ∈ bank, n ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      let key := node.replayedKeys pattern (terminalDistillationLeaves bank)
      f (tup [unary n,tup (List.ofFn fun i => [pattern i]),
        input (fun j : Fin 4 => (node.childLeaf j).val),distillationKeyRecords bank]) =
        distillationPadColumnBank pattern (fun j => (key j).1) (fun j => (key j).2) := by
  obtain ⟨one,hOne,ho⟩ := nodePadColumn_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let flip (w : Str) := lookup (tup [pair 1 w,field 1 (pair 0 w)])
  have hFlip : PolyTimeComputable flip := hLookup.comp ((hPair 1).tup2 ((hField 1).comp (hPair 0)))
  let args (w : Str) := tup [field 2 (pair 0 w),pair 1 w,field 3 (pair 0 w),flip w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 2 ∘ pair 0,pair 1,field 3 ∘ pair 0,flip]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hField 2).comp (hPair 0)
    · exact hPair 1
    · exact (hField 3).comp (hPair 0)
    · exact hFlip
  let emit := selfDelim ∘ one ∘ args
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hOne.comp hArgs)
  obtain ⟨loop,hLoop,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [same w,field 0 w]),hLoop.comp (hSame.tup2 (hField 0)),?_⟩
  intro depth n node pattern bank hFit hRows hSmall key
  let bits := List.ofFn (fun i : Fin n => [pattern i])
  let query := input (fun j : Fin 4 => (node.childLeaf j).val)
  let a : Fin 4 → Str := ![unary n,tup bits,query,distillationKeyRecords bank]
  let hdr := tup (List.ofFn a)
  have hSame' : same hdr = hdr := by simp [same,StringTransducers.rewriteBits]
  have hN : field 0 hdr = unary n := hF 0 a
  let result (i : Fin n) := distillationPadColumn (pattern i) (fun j => (key j).1 i) (fun j => (key j).2 i)
  have hAt (i : Fin n) : emit (tup [hdr,unary i.val]) = selfDelim (result i) := by
    let w := tup [hdr,unary i.val]
    have h0 : pair 0 w = hdr := hP 0 ![hdr,unary i.val]
    have h1 : pair 1 w = unary i.val := hP 1 ![hdr,unary i.val]
    have hFlip' : flip w = [pattern i] := by
      change lookup (tup [pair 1 w,field 1 (pair 0 w)]) = _
      rw [h0,h1,show field 1 hdr = tup bits from hF 1 a,hl _ _ (by simp [bits])]
      simp [bits]
    change selfDelim (one (tup [field 2 (pair 0 w),pair 1 w,field 3 (pair 0 w),flip w])) = _
    rw [h0,h1,show field 2 hdr = query from hF 2 a,show field 3 hdr = distillationKeyRecords bank from hF 3 a,hFlip']
    exact congrArg selfDelim (ho node pattern bank i hFit hRows hSmall)
  change loop (tup [same hdr,field 0 hdr]) = tup (List.ofFn result)
  rw [hSame',hN,hs,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => emit (tup [hdr,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hAt i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

end QSampVerif.Distillation
