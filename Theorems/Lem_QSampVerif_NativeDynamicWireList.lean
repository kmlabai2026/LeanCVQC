import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false

namespace QSampVerif.NativeDynamicWireList

open QAlgorithms.Complexity UnaryTupleArithmetic

/-- Serialize a dynamic ordered wire list from a unary length program and a
unary address program for any individual element. -/
theorem wireList_polytime {D : Type} {k : ℕ} {ambient : D → ℕ}
    (args : D → Fin k → ℕ) {count : (Fin k → ℕ) → ℕ} (hCount : HasProgram count)
    (wires : ∀ d, Fin (count (args d)) ↪ Fin (ambient d))
    (value : (Fin (k + 1) → ℕ) → ℕ) (hValue : HasProgram value)
    (he : ∀ d i, value (Fin.snoc (args d) i.val) = (wires d i).val) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = wireList (List.ofFn (wires d)) := by
  obtain ⟨field, hField, hFieldSpec⟩ := hValue
  obtain ⟨f, hf, hs⟩ := NativeTemplateStream.indexedTupleRows_polytime
    (StringTransducers.selfDelim_polytime.comp hField) hCount
  refine ⟨f, hf, fun d => ?_⟩
  rw [hs, ← TicketRows.finRange_values, List.flatMap_map]
  simp only [wireList, List.ofFn_eq_map, List.map_map, Function.comp_def, tup, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [hFieldSpec, he]

end QSampVerif.NativeDynamicWireList
