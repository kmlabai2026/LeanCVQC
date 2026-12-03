import Theorems.Lem_QSampVerif_BrickworkGatePlacementProgram
import Theorems.Lem_QSampVerif_SourceGateRecords

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Active instructions from a serialized native circuit fill one
brickwork slot each, in their original execution order. -/
theorem brickworkNativeSlots_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (c : Layered n),
      f (encCirc c) = tup (c.flatten.map (brickworkGateSlotCode ∘ some)) := by
  obtain ⟨flatten,hFlatten,hf⟩ := CircuitCodeParser.flattenCode_polytime
  obtain ⟨records,hRecords,hr⟩ := SourceGateRecords.normalizedRecords_polytime
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let raise (w : Str) := selfDelim (tup [inc (field 0 w),field 1 w,field 2 w])
  have hRaise : PolyTimeComputable raise := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime [inc ∘ field 0,field 1,field 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hInc.comp (hField 0)
    · exact hField 1
    · exact hField 2
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hRaise
  refine ⟨map ∘ records ∘ flatten,hMap.comp (hRecords.comp hFlatten),?_⟩
  intro n c
  change map (records (flatten (encCirc c))) = _
  rw [hf,CircuitCodeParser.flattenCode,hr,hm,List.flatMap_map]
  have hRecord (op i j : ℕ) : raise (SourceGateRecords.record op i j) =
      selfDelim (tup [unary (op+1),unary i,unary j]) := by
    let w := SourceGateRecords.record op i j
    change selfDelim (tup [inc (field 0 w),field 1 w,field 2 w]) = _
    rw [show field 0 w = unary op from hF 0 ![unary op,unary i,unary j],
      show field 1 w = unary i from hF 1 ![unary op,unary i,unary j],
      show field 2 w = unary j from hF 2 ![unary op,unary i,unary j]]
    simp [inc,StringTransducers.rewriteBits,unary,List.replicate_succ]
  have hOne (g : Instr n) : raise (SourceGateRecords.gateRecord g) = selfDelim (brickworkGateSlotCode (some g)) := by
    cases g <;> exact hRecord _ _ _
  simp only [tup,List.flatMap_map,Function.comp_def,hOne]

end QSampVerif
