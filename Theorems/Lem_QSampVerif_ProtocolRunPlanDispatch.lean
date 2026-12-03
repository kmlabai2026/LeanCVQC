import Theorems.Lem_QSampVerif_ProtocolRunPlanProgram

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

private def kindIndex : PreparationTreeKind → Fin 5
  | .zero => 0
  | .plus => 1
  | .hadamard => 2
  | .cnotPair => 3
  | .ccz => 4

private def kindAt : Fin 5 → PreparationTreeKind := ![.zero,.plus,.hadamard,.cnotPair,.ccz]

private theorem kindAt_index (k : PreparationTreeKind) : kindAt (kindIndex k) = k := by cases k <;> rfl

private theorem kindIndex_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ k : PreparationTreeKind, f k.code = unary (kindIndex k).val := by
  let advance (q : Fin 8) (b : Bool) : Fin 8 := ⟨(2*q.val+b.toNat)%8,Nat.mod_lt _ (by decide)⟩
  refine ⟨fun w => unary (w.foldl advance 0).val,FiniteStateReadout.polytime advance (fun i => unary i.val) 0,?_⟩
  intro k
  cases k <;> rfl

/-- Select the actual run-plan compiler using its public preparation type.
The paired tape interval and shared permutation tape remain private. -/
theorem preparationRunPlanDispatch_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (k : PreparationTreeKind) v, 1 ≤ v → ∀ ell bits (raw : Str)
      (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      let tape := preparationRunTapeFromWord k ell bits raw
      f (tup [tup [runPlanHeader v ell bits,List.ofFn πTape],tup [k.code,raw]]) =
        tup ((preparationRunPlans v π tape).map MBQCCopyPlan.encode) := by
  obtain ⟨index,hIndex,hi⟩ := kindIndex_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  choose render hRender hs using (fun i : Fin 5 => preparationRunPlansFromWord_polytime (kindAt i))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let which := index ∘ field 0 ∘ field 1
  have hWhich : PolyTimeComputable which := hIndex.comp ((hField 0).comp (hField 1))
  let input (w : Str) := tup [field 0 (field 0 w),field 1 (field 0 w),field 1 (field 1 w)]
  have hInput : PolyTimeComputable input := by
    apply tuple_polytime [field 0 ∘ field 0,field 1 ∘ field 0,field 1 ∘ field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (hField 0).comp (hField 0)
    · exact (hField 1).comp (hField 0)
    · exact (hField 1).comp (hField 1)
  let choices (w : Str) := tup ((List.ofFn render).map fun f => f (input w))
  have hChoices : PolyTimeComputable choices := by
    have h := tuple_polytime ((List.ofFn render).map fun f => f ∘ input) (by
      intro g hg
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      exact (hRender i).comp hInput)
    simpa only [choices,List.map_map,Function.comp_def] using h
  refine ⟨fun w => pick (tup [which w,choices w]),hPick.comp (hWhich.tup2 hChoices),?_⟩
  intro k v hv ell bits raw πTape π tape
  let header := tup [runPlanHeader v ell bits,List.ofFn πTape]
  let tail := tup [k.code,raw]
  let w := tup [header,tail]
  have h0 : field 0 w = header := hF 0 ![header,tail]
  have h1 : field 1 w = tail := hF 1 ![header,tail]
  have hWhichEq : which w = unary (kindIndex k).val := by
    change index (field 0 (field 1 w)) = _
    rw [h1,show field 0 tail = k.code from hF 0 ![k.code,raw],hi]
  have hInputEq : input w = tup [runPlanHeader v ell bits,List.ofFn πTape,raw] := by
    change tup [field 0 (field 0 w),field 1 (field 0 w),field 1 (field 1 w)] = _
    rw [h0,h1,show field 0 header = runPlanHeader v ell bits from hF 0 ![runPlanHeader v ell bits,List.ofFn πTape],
      show field 1 header = List.ofFn πTape from hF 1 ![runPlanHeader v ell bits,List.ofFn πTape],
      show field 1 tail = raw from hF 1 ![k.code,raw]]
  let options := (List.ofFn render).map fun f => f (input w)
  change pick (tup [which w,tup options]) = _
  rw [hWhichEq,hp _ _ (by simp [options])]
  change ((List.ofFn render).map fun f => f (input w))[(kindIndex k).val] = _
  rw [List.getElem_map,List.getElem_ofFn,hInputEq,hs _ v hv ell bits raw πTape,kindAt_index]

end QSampVerif
