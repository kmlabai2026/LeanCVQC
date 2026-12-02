import Definitions.Def_QSampVerif_ClassicalVerifier
import Theorems.Lem_QSampVerif_TranscriptFieldSelector
import Theorems.Lem_QSampVerif_TupleFieldEmitter
import Theorems.Lem_QSampVerif_StringTransducers

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

/-- Access a reply in the published verifier view using one polynomial-time program
for every transcript length. The returned data has the verifier's prescribed truncation. -/
theorem verifierReplyField_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input coins : Str) (before after : List (Str × Str)) (msg reply : Str),
        f (tup [encNat (2 * before.length + 1), V.view input coins (before ++ (msg, reply) :: after)]) =
          reply.take (V.msgBound input) := by
  obtain ⟨index, hIndex, hIndexEq⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨view, hView, hViewEq⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨inner, hInner, hInnerEq⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨select, hSelect, hSelectEq⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  refine ⟨fun s => select (index s ++ inner (view s)), hSelect.comp (hIndex.append (hInner.comp hView)), ?_⟩
  intro V input coins before after msg reply
  let extract (p : Str × Str) := [p.1.take (V.msgBound input), p.2.take (V.msgBound input)]
  let n := 2 * before.length + 1
  let fields := tup ((before ++ (msg, reply) :: after).flatMap extract)
  let encodedView := tup [input, coins, fields]
  let s := tup [encNat n, encodedView]
  have hFirst : index s = encNat n := by
    simpa only [s, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] using
      hIndexEq [] rfl (encNat n) (selfDelim encodedView)
  have hSecond : view s = encodedView := by
    simpa only [s, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] using
      hViewEq [encNat n] rfl encodedView []
  have hContent : inner encodedView = fields := by
    simpa only [encodedView, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using
      hInnerEq [input, coins] rfl fields []
  let preceding := before.flatMap extract ++ [msg.take (V.msgBound input)]
  have hCount (tr : List (Str × Str)) : (tr.flatMap extract).length = 2 * tr.length := by
    induction tr with
    | nil => rfl
    | cons pair tr ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      change 2 + 2 * tr.length = 2 * (tr.length + 1)
      omega
  have hPrefix : preceding.length = n := by simp [preceding, n, hCount]
  have hFields : fields = tup preceding ++ selfDelim (reply.take (V.msgBound input)) ++ tup (after.flatMap extract) := by
    simp [fields, preceding, extract, tup, List.flatMap_append, List.append_assoc]
  change select (index s ++ inner (view s)) = _
  rw [hFirst, hSecond, hContent, hFields, ← hPrefix]
  exact hSelectEq preceding _ _

/-- Recover the current round from the actual verifier view, for every bounded
transcript and every number of completed rounds. -/
theorem verifierTranscriptLength_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input coins : Str) (tr : List (Str × Str)),
        f (V.view input coins tr) = unary tr.length := by
  obtain ⟨get, hGet, hGetEq⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨count, hCount, hCountEq⟩ := TranscriptFieldSelector.countTuplePairs_polytime
  refine ⟨count ∘ get, hCount.comp hGet, ?_⟩
  intro V input coins tr
  let trim (p : Str × Str) : Str × Str := (p.1.take (V.msgBound input), p.2.take (V.msgBound input))
  let kept := tr.map trim
  let data := tup (kept.flatMap fun p => [p.1, p.2])
  have hView : V.view input coins tr = tup [input, coins, data] := by
    simp only [ClassicalVerifier.view, data, kept, List.flatMap_map, Function.comp_def, trim]
  have hRead : get (tup [input, coins, data]) = data := by
    simpa only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using
      hGetEq [input, coins] rfl data []
  rw [Function.comp_apply, hView, hRead]
  simpa only [kept, List.length_map] using hCountEq kept

end QSampVerif
