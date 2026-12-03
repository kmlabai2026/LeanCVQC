import Theorems.Lem_QSampVerif_NativeDistillationSurvivorScan
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem parity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ w : List (ZMod 2), f (w.map (fun b => decide (b = 1))) = [decide (w.sum = 1)] := by
  let out (b : Bool) := [b]
  refine ⟨fun w => out (w.foldl Bool.xor false),FiniteStateReadout.polytime Bool.xor out false,?_⟩
  have hAdd (a b : ZMod 2) : Bool.xor (decide (a = 1)) (decide (b = 1)) = decide (a+b = 1) := by decide +revert
  have h (w : List (ZMod 2)) (a : ZMod 2) :
      (w.map (fun b => decide (b = 1))).foldl Bool.xor (decide (a = 1)) = decide (a+w.sum = 1) := by
    induction w generalizing a with
    | nil => simp
    | cons b bs ih => rw [List.map_cons,List.foldl_cons,hAdd,ih,List.sum_cons,add_assoc]
  intro w
  change out ((w.map (fun b => decide (b = 1))).foldl Bool.xor false) = _
  rw [show false = decide ((0 : ZMod 2) = 1) by decide,h]
  simp [out]

private theorem survivorBitMask_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (selected bit : Bool), f [selected,bit] = [selected && bit] := by
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => [w.getD 0 false && w.getD 1 false])
  refine ⟨f,hf,fun inc b => ?_⟩
  rw [h _ (by simp)]
  rfl

open Classical in
/-- Read a full unary-width table of leaf bits and sum exactly the bits
that propagate to the survivor. The runtime does not iterate a growing
quantum or verifier state. -/
theorem distillationSurvivorSum_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ height stride (value : ℕ → ZMod 2), 0 < stride → stride < 4 →
      f (tup [unary (4^height),unary stride,
        tup ((List.range (4^height)).map fun i => [decide (value i = 1)])]) =
        [decide (((distillationSurvivorOffsets stride height).map value).sum = 1)] := by
  obtain ⟨hit,hHit,hh⟩ := distillationSurvivorHit_polytime
  obtain ⟨look,hLook,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨keep,hKeep,hk⟩ := survivorBitMask_polytime
  obtain ⟨parity,hParity,hp⟩ := parity_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [field 0 (pair 0 w),field 1 (pair 0 w),pair 1 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0 ∘ pair 0,field 1 ∘ pair 0,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hField 0).comp (hPair 0)
    · exact (hField 1).comp (hPair 0)
    · exact hPair 1
  let bit (w : Str) := look (tup [pair 1 w,field 2 (pair 0 w)])
  have hBit : PolyTimeComputable bit := hLook.comp ((hPair 1).tup2 ((hField 2).comp (hPair 0)))
  let emit (w : Str) := keep (hit (args w) ++ bit w)
  have hEmit : PolyTimeComputable emit := hKeep.comp ((hHit.comp hArgs).append hBit)
  obtain ⟨scan,hScan,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => parity (scan (tup [same w,field 0 w])),hParity.comp (hScan.comp (hSame.tup2 (hField 0))),?_⟩
  intro depth stride value h0 h4
  let size := 4^depth
  let bytes := (List.range size).map fun i => [decide (value i = 1)]
  let hdr := tup [unary size,unary stride,tup bytes]
  let good := distillationSurvivorOffsets stride depth
  let masked (i : ℕ) := if i ∈ good then value i else 0
  have hSame' : same hdr = hdr := by simp [same,StringTransducers.rewriteBits]
  have hSize : field 0 hdr = unary size := hF 0 ![unary size,unary stride,tup bytes]
  have hRow (i : ℕ) (hi : i < size) : emit (tup [hdr,unary i]) = [decide (masked i = 1)] := by
    let w := tup [hdr,unary i]
    have hHdr : pair 0 w = hdr := hP 0 ![hdr,unary i]
    have hIndex : pair 1 w = unary i := hP 1 ![hdr,unary i]
    have hArgs' : args w = input (![size,stride,i] : Fin 3 → ℕ) := by
      change tup [field 0 (pair 0 w),field 1 (pair 0 w),pair 1 w] = _
      rw [hHdr,hIndex,hSize,show field 1 hdr = unary stride from hF 1 ![unary size,unary stride,tup bytes]]
      rfl
    have hBit' : bit w = [decide (value i = 1)] := by
      change look (tup [pair 1 w,field 2 (pair 0 w)]) = _
      rw [hHdr,hIndex,show field 2 hdr = tup bytes from hF 2 ![unary size,unary stride,tup bytes],
        hl _ _ (by simpa [bytes] using hi)]
      simp [bytes]
    change keep (hit (args w) ++ bit w) = _
    rw [hArgs',hBit',hh depth stride i h0 h4 hi]
    change keep [decide (i ∈ good),decide (value i = 1)] = _
    rw [hk]
    by_cases hMem : i ∈ good <;> simp [hMem,masked]
  have hSum : ((List.range size).map masked).sum = (good.map value).sum := by
    let pred := fun i => decide (i ∈ good)
    have hFilter : (List.range size).filter pred = good := by
      apply List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _)
      · rw [show good = distillationSurvivorOffsets stride depth from rfl,
          distillationSurvivorOffsets_eq_scan _ _ h0 h4]
        exact List.pairwise_lt_range.filter _
      · intro i
        simp only [List.mem_filter,List.mem_range,pred,decide_eq_true_eq]
        exact ⟨And.right,fun hMem => ⟨by
          rw [show good = distillationSurvivorOffsets stride depth from rfl,
            distillationSurvivorOffsets_eq_scan _ _ h0 h4] at hMem
          exact List.mem_range.mp (List.mem_filter.mp hMem).1,hMem⟩⟩
    rw [← hFilter]
    have hMasked (xs : List ℕ) : (xs.map masked).sum = ((xs.filter pred).map value).sum := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        by_cases he : x ∈ good <;> simp [pred,masked,he,ih]
    exact hMasked _
  change parity (scan (tup [same hdr,field 0 hdr])) = _
  rw [hSame',hSize,hs,List.flatMap_congr (fun i hi => hRow i (List.mem_range.mp hi))]
  have hBits :
      (List.range size).flatMap (fun i => [decide (masked i = 1)]) =
        ((List.range size).map masked).map (fun b => decide (b = 1)) := by
    simpa only [List.flatMap_map,List.map_map,Function.comp_def] using
      List.flatMap_singleton' ((List.range size).map fun i => decide (masked i = 1))
  rw [hBits,hp,hSum]

end QSampVerif.Distillation
