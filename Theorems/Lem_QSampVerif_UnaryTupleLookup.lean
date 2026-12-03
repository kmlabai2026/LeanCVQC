import Theorems.Lem_QSampVerif_HonestSourceEvalPacket

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

/-- The variable-index tuple selector with an ordinary two-field input. -/
theorem unaryTupleLookup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (items : List Str) (i : ℕ) (h : i < items.length),
      f (tup [unary i, tup items]) = items[i] := by
  obtain ⟨read, hRead, hR⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  refine ⟨fun w => read (frame (field 0 w) ++ field 1 w),
    hRead.comp (((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).append (hField 1)), ?_⟩
  intro items i hi
  let w := tup [unary i, tup items]
  have h₀ : field 0 w = unary i := hF 0 ![unary i, tup items]
  have h₁ : field 1 w = tup items := hF 1 ![unary i, tup items]
  have hFrame : frame (unary i) = encNat i := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hTake : (items.take i).length = i := by simp [Nat.min_eq_left hi.le]
  have hSplit : items = items.take i ++ items[i] :: items.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  change read (frame (field 0 w) ++ field 1 w) = _
  rw [h₀, h₁, hFrame]
  conv_lhs => rw [hSplit]
  have he := hR (items.take i) items[i] (tup (items.drop (i+1)))
  rw [hTake] at he
  simpa only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc] using he

end QSampVerif
