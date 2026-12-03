import Theorems.Lem_QSampVerif_HonestSourceEvalPacket

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Select one of a fixed finite family of certified programs. Every program
receives the same payload, and a unary index chooses the returned string. -/
theorem finiteProgramChoice_polytime {n : ℕ} (p : Fin n → Str → Str)
    (hp : ∀ i, PolyTimeComputable (p i)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ i : Fin n, ∀ payload : Str,
      f (tup [unary i.val, payload]) = p i payload := by
  obtain ⟨select, hSelect, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let frame := TicketWordAssembly.affineField 1 0
  let programs := List.ofFn p
  let outputs (w : Str) := tup (programs.map fun q => q w)
  have hOutputs : PolyTimeComputable outputs := by
    apply tuple_polytime programs
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hp i
  refine ⟨fun w => select (frame (field 0 w) ++ outputs (field 1 w)),
    hSelect.comp (((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).append
      (hOutputs.comp (hField 1))), ?_⟩
  intro i payload
  let t := tup (List.ofFn (![unary i.val, payload] : Fin 2 → Str))
  have h₀ : field 0 t = unary i.val := hF 0 _
  have h₁ : field 1 t = payload := hF 1 _
  have hFrame : frame (unary i.val) = encNat i.val := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  let all := programs.map fun q => q payload
  have hi : i.val < all.length := by simp [all, programs]
  have hSplit : all = all.take i.val ++ all[i.val] :: all.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hLen : (all.take i.val).length = i.val := by simp [min_eq_left hi.le]
  have hValue : all[i.val] = p i payload := by simp [all, programs]
  change select (frame (field 0 t) ++ outputs (field 1 t)) = _
  rw [h₀, h₁, hFrame]
  change select (encNat i.val ++ tup all) = _
  conv_lhs => rw [hSplit]
  rw [hValue]
  have h := hs (all.take i.val) (p i payload) (tup (all.drop (i.val + 1)))
  rw [hLen] at h
  simpa only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc] using h

end QSampVerif
