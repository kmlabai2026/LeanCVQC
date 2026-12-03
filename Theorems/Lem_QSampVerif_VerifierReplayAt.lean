import Theorems.Lem_QSampVerif_VerifierStateReplay

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Replay a slice of the actual clipped transcript at a supplied
chronological address. This is used for the target CCZ subroutine, whose
start depends on the current literal compiled instruction. -/
theorem verifierReplayTranscriptAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) x tape (tr : List (Str × Str)) (start horizon : ℕ) (seed context : Str),
      f (tup [V.view x tape tr,unary start,unary horizon,seed,context]) =
        tup (verifierReplayTranscript start horizon seed context (V.msgBound x) tr) := by
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨raw,hRaw,hr⟩ := verifierClippedReply_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨minimum,hMinimum,hm⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (argument 0) (argument 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let cell (j : Fin 5) := field j ∘ pair 0
  have hAt (j : Fin 5) : PolyTimeComputable (cell j) := (hField j).comp (hPair 0)
  let offset (w : Str) := cell 1 w ++ pair 1 w
  have hOffset : PolyTimeComputable offset := (hAt 1).append (hPair 1)
  let reply (w : Str) := raw (tup [cell 0 w,offset w])
  have hReply : PolyTimeComputable reply := hRaw.comp ((hAt 0).tup2 hOffset)
  let fields := [cell 4,pair 1,reply]
  let emit (w : Str) := selfDelim (tup (fields.map fun f => f w))
  have hEmit : PolyTimeComputable emit := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime fields
    intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hAt 4
    · exact hPair 1
    · exact hReply
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let relative (w : Str) := subtract (tup [count (field 0 w),field 1 w])
  have hRelative : PolyTimeComputable relative := hSubtract.comp ((hCount.comp (hField 0)).tup2 (hField 1))
  let number (w : Str) := minimum (tup [relative w,field 2 w])
  have hNumber : PolyTimeComputable number := hMinimum.comp (hRelative.tup2 (hField 2))
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => selfDelim (field 3 w) ++ loop (tup [w,number w]),
    (StringTransducers.selfDelim_polytime.comp (hField 3)).append (hLoop.comp (hIdentity.tup2 hNumber)),?_⟩
  intro V x tape tr start horizon seed context
  let view := V.view x tape tr
  let a : Fin 5 → Str := ![view,unary start,unary horizon,seed,context]
  let w := tup (List.ofFn a)
  let completed := min (tr.length-start) horizon
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hRelative' : relative w = unary (tr.length-start) := by
    change subtract (tup [count (field 0 w),field 1 w]) = _
    rw [show field 0 w = view from hA 0,show count view = unary tr.length from hc V x tape tr,hA 1]
    exact hs ![tr.length,start]
  have hNumber' : number w = unary completed := by
    change minimum (tup [relative w,field 2 w]) = _
    rw [hRelative',show field 2 w = unary horizon from hA 2]
    have h := hm ![tr.length-start,horizon]
    change minimum (tup [unary (tr.length-start),unary horizon]) = unary (if tr.length-start < horizon then tr.length-start else horizon) at h
    rw [h]
    by_cases h : tr.length-start < horizon
    · simp [h,completed,Nat.min_eq_left h.le]
    · simp [h,completed,Nat.min_eq_right (Nat.le_of_not_gt h)]
  have hEmit' (i : ℕ) (hI : i ∈ List.range completed) : emit (tup [w,unary i]) =
      selfDelim (verifierReplayRecord context i ((((tr[start+i]?).map Prod.snd).getD []).take (V.msgBound x))) := by
    let p := tup [w,unary i]
    have hHead : pair 0 p = w := hP 0 ![w,unary i]
    have hIndex : pair 1 p = unary i := hP 1 ![w,unary i]
    have hAt' (j : Fin 5) : cell j p = a j := (congrArg (field j) hHead).trans (hA j)
    have hAbs : offset p = unary (start+i) := by
      change cell 1 p ++ pair 1 p = _
      rw [hAt' 1,hIndex]
      exact (List.replicate_add start i true).symm
    have hlt : start+i < tr.length := by
      have hi := (List.mem_range.mp hI).trans_le (Nat.min_le_left (tr.length-start) horizon)
      omega
    have hReply' : reply p = tr[start+i].2.take (V.msgBound x) := by
      change raw (tup [cell 0 p,offset p]) = _
      rw [show cell 0 p = view from hAt' 0,hAbs]
      exact hr V x tape tr ⟨start+i,hlt⟩
    change selfDelim (tup [cell 4 p,pair 1 p,reply p]) = _
    rw [hAt' 4,hIndex,hReply',List.getElem?_eq_getElem hlt,Option.map_some,Option.getD_some]
    rfl
  change selfDelim (field 3 w) ++ loop (tup [w,number w]) = _
  rw [show field 3 w = seed from hA 3,hNumber',hl,List.flatMap_congr hEmit']
  simp only [verifierReplayTranscript,tup,List.flatMap_cons,List.flatMap_map]
  rfl

end QSampVerif
