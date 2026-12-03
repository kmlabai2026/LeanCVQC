import Theorems.Lem_QSampVerif_IndexedTapeSegments

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

/-- Unary length of a list of self-delimiting fields. -/
theorem framedListLength_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (fields : List Str), f (tup fields) = unary fields.length := by
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨map,hMap,?_⟩
  intro fields
  rw [hm]
  have h1 (s : Str) : one s = [true] := by simp [one,StringTransducers.rewriteBits]
  induction fields with
  | nil => rfl
  | cons s tail ih =>
    rw [List.flatMap_cons,h1,ih]
    rfl

/-- Drop the first framed field while keeping the remaining fields in
order. The input also supplies the number of fields to retain. -/
theorem framedListTail_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (head : Str) (tail : List Str),
      f (tup [tup (head::tail),unary tail.length]) = tup tail := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let row (w : Str) := selfDelim (lookup (tup [inc (field 1 w),field 0 w]))
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (hLookup.comp ((hInc.comp (hField 1)).tup2 (hField 0)))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨f,hf,?_⟩
  intro head tail
  let table := tup (head::tail)
  have hAt (j : ℕ) (hj : j < tail.length) : row (tup [table,unary j]) = selfDelim tail[j] := by
    let w := tup [table,unary j]
    change selfDelim (lookup (tup [inc (field 1 w),field 0 w])) = _
    rw [show field 1 w = unary j from hF 1 ![table,unary j],show field 0 w = table from hF 0 ![table,unary j]]
    have hIncEq : inc (unary j) = unary (j+1) := by
      simp [inc,StringTransducers.rewriteBits,unary,List.replicate_succ]
    rw [hIncEq,show table = tup (head::tail) from rfl,hl _ _ (by simpa using hj),List.getElem_cons_succ]
  change f (tup [table,unary tail.length]) = _
  rw [hs]
  have hTail : ((List.range tail.length).map fun j => row (tup [table,unary j])) = tail.map selfDelim := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      rw [List.getElem_map,List.getElem_range,List.getElem_map]
      exact hAt j (by simpa using h1)
  change ((List.range tail.length).map fun j => row (tup [table,unary j])).flatten = _
  rw [hTail]
  rfl

end QSampVerif
