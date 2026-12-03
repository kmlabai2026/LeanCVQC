import Theorems.Lem_QSampVerif_ProtocolTargetLiveReplay
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout Distillation

/-- A completed target gate is replayed from the original verifier
context at its literal compiled gate index. The callback can use that
index to locate all of the gate's chronological replies. -/
def targetLiveCompiledInstructions (lam : ℕ) (C : TargetCircuit) (completed : ℕ) (context : Str) : List (Bool × Str) :=
  let tags := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  (List.range completed).map fun i => (tags.getD i false,tup [context,unary i])

theorem targetLiveCompiledInstructions_at (lam : ℕ) (C : TargetCircuit) (completed : ℕ) (context : Str)
    (i : Fin (compiledTargetWord lam C).length) (h : i.val < completed) :
    (targetLiveCompiledInstructions lam C completed context)[i.val]? =
      some (PhysicalEmitter.gateTag ((compiledTargetWord lam C)[i]),tup [context,unary i.val]) := by
  rw [targetLiveCompiledInstructions,List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_range] using h),
    List.getElem_range,Option.map_some,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),
    List.getElem_map]
  rfl

private theorem const_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Construct the actual sequence of live-table feedback requests up to
any fixed completed gate count, keeping the verifier context unchanged. -/
theorem targetLiveCompiledReplayRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C completed cap seed context, completed ≤ (compiledTargetWord lam C).length →
      f (tup [commonInput lam C,unary completed,unary cap,seed,context]) =
        tup (targetLiveReplayRecords cap seed (targetLiveCompiledInstructions lam C completed context)) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let tagHeader := tags ∘ compile ∘ field 0 ∘ pair 0
  have hTagHeader : PolyTimeComputable tagHeader := hTags.comp (hCompile.comp ((hField 0).comp (hPair 0)))
  let find (w : Str) := slice (tup [tagHeader w,pair 1 w,unary 1])
  have hFind : PolyTimeComputable find := by
    apply hSlice.comp
    apply tuple_polytime [tagHeader,pair 1,(fun _ => unary 1)]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hTagHeader
    · exact hPair 1
    · exact const_polytime _
  let code (w : Str) := unary (if w.head?.getD false then 2 else 1)
  obtain ⟨operation,hOperation,hOp⟩ := FiniteStateReadout.bounded_polytime 1 code
  let payload (w : Str) := tup [field 4 (pair 0 w),pair 1 w]
  have hPayload : PolyTimeComputable payload := ((hField 4).comp (hPair 0)).tup2 (hPair 1)
  let rowFS := [operation ∘ find,payload,field 2 ∘ pair 0]
  let row (w : Str) := selfDelim (tup (rowFS.map fun f => f w))
  have hRow : PolyTimeComputable row := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime rowFS
    intro f hf
    simp only [rowFS,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hOperation.comp hFind
    · exact hPayload
    · exact (hField 2).comp (hPair 0)
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let seed (w : Str) := selfDelim (tup [unary 0,field 3 w,field 2 w])
  have hSeed : PolyTimeComputable seed := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime [(fun _ => unary 0),field 3,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact const_polytime _
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => seed w ++ loop (tup [w,field 1 w]),
    hSeed.append (hLoop.comp (hIdentity.tup2 (hField 1))),?_⟩
  intro lam C completed cap initial context hFit
  let x := commonInput lam C
  let bits := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  let a : Fin 5 → Str := ![x,unary completed,unary cap,initial,context]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hSeed' : seed w = selfDelim (targetLiveReplayRecord cap 0 initial) := by
    change selfDelim (tup [unary 0,field 3 w,field 2 w]) = _
    rw [hA,hA]
    rfl
  have hOne (i : ℕ) (hi : i ∈ List.range completed) :
      row (tup [w,unary i]) = selfDelim (targetLiveReplayRecord cap (if bits.getD i false then 2 else 1)
        (tup [context,unary i])) := by
    let p := tup [w,unary i]
    have hH : pair 0 p = w := hP 0 ![w,unary i]
    have hI : pair 1 p = unary i := hP 1 ![w,unary i]
    have hTags' : tagHeader p = bits := by
      change tags (compile (field 0 (pair 0 p))) = _
      rw [hH,show field 0 w = x from hA 0,show compile x = PhysicalEmitter.encodeWord (compiledTargetWord lam C) from hc lam C,ht]
    have hLt : i < bits.length := by
      simpa only [bits,List.length_map] using (List.mem_range.mp hi).trans_le hFit
    have hFind' : find p = [bits.getD i false] := by
      change slice (tup [tagHeader p,pair 1 p,unary 1]) = _
      rw [hTags',hI,hs _ _ _ (by omega),List.getD_eq_getElem _ _ hLt,List.drop_eq_getElem_cons hLt]
      rfl
    change selfDelim (tup [operation (find p),tup [field 4 (pair 0 p),pair 1 p],field 2 (pair 0 p)]) = _
    rw [hFind',hOp _ (by simp),hH,hI,hA,hA]
    rfl
  change seed w ++ loop (tup [w,field 1 w]) = _
  rw [hSeed',show field 1 w = unary completed from hA 1,hl,List.flatMap_congr hOne]
  simp only [targetLiveReplayRecords,targetLiveCompiledInstructions,tup,List.map_map,List.flatMap_cons,
    List.flatMap_map,Function.comp_def,bits]

/-- Run the live-table controller directly on the original compiled gate
prefix and the supplied verifier context. -/
theorem targetLiveReplayFromCompiled_polytime {advance : Bool → Str → Str → Option Str}
    (hStep : ∀ tag : Bool, ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C completed cap seed context, completed ≤ (compiledTargetWord lam C).length →
        let instructions := targetLiveCompiledInstructions lam C completed context
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some seed))).length ≤ cap) →
        f (tup [commonInput lam C,unary completed,unary cap,seed,context]) =
          encOpt (instructions.foldl (targetLiveAdvance advance) (some seed)) := by
  obtain ⟨records,hRecords,hr⟩ := targetLiveCompiledReplayRecords_polytime
  obtain ⟨replay,hReplay,h⟩ := targetLiveReplay_polytime hStep
  refine ⟨replay ∘ records,hReplay.comp hRecords,?_⟩
  intro lam C completed cap seed context hFit instructions hCap
  change replay (records (tup [commonInput lam C,unary completed,unary cap,seed,context])) = _
  rw [hr lam C completed cap seed context hFit]
  exact h cap seed instructions hCap

end QSampVerif
