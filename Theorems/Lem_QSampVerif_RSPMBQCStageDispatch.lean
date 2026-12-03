import Theorems.Lem_QSampVerif_RSPPreparedMBQCInput

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Dispatch the literal source, edge, and terminal messages against the
same transcript length. Only the two public downgrade bits are sent. -/
theorem rspMBQCStageDispatch_polytime {source edge terminal : Str → Str}
    (hSource : PolyTimeComputable source) (hEdge : PolyTimeComputable edge) (hTerminal : PolyTimeComputable terminal) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds terminalFirst m : ℕ) (plans : List MBQCCopyPlan),
        let view := V.view x tape tr
        let args := rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans
        f args = if tr.length < sourceRounds then source view else
          if tr.length < terminalFirst then edge (rspPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape view plans)
          else (terminal args).take 2 := by
  obtain ⟨clock,hClock,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨select,hSelect,hs⟩ := unaryTupleLookup_polytime
  obtain ⟨take,hTake,ht⟩ := takePrefix_polytime
  obtain ⟨phase,hPhase,hp⟩ := ifLt (argument (0 : Fin 3)) (argument 1) (constant 0)
    (ifLt (argument 0) (argument 2) (constant 1) (constant 2))
  choose field hField hF using (fun i : Fin 7 => tupField_polytime i)
  let selectInput (w : Str) := tup [clock (field 5 w),field 0 w,field 1 w]
  have hSelectInput : PolyTimeComputable selectInput := by
    apply tuple_polytime [clock ∘ field 5,field 0,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hClock.comp (hField 5)
    · exact hField 0
    · exact hField 1
  let edgeInput (w : Str) := tup [field 0 w,field 0 w,field 2 w,field 3 w,field 4 w,field 5 w,field 6 w]
  have hEdgeInput : PolyTimeComputable edgeInput := by
    apply tuple_polytime [field 0,field 0,field 2,field 3,field 4,field 5,field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply hField
  let two := StringTransducers.rewriteBits (unary 2) [] (fun _ => [])
  have hTwo : PolyTimeComputable two := StringTransducers.rewriteBits_polytime ..
  let last (w : Str) := take (tup [two w,terminal w])
  have hLast : PolyTimeComputable last := hTake.comp (hTwo.tup2 hTerminal)
  let choices (w : Str) := tup [source (field 5 w),edge (edgeInput w),last w]
  have hChoices : PolyTimeComputable choices := by
    apply tuple_polytime [source ∘ field 5,edge ∘ edgeInput,last]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hSource.comp (hField 5)
    · exact hEdge.comp hEdgeInput
    · exact hLast
  refine ⟨fun w => select (tup [phase (selectInput w),choices w]),
    hSelect.comp ((hPhase.comp hSelectInput).tup2 hChoices),?_⟩
  intro V x tape keyTape maskTape tr sourceRounds terminalFirst m plans view args
  let a : Fin 7 → Str := ![unary sourceRounds,unary terminalFirst,unary m,keyTape,maskTape,view,tup (plans.map MBQCCopyPlan.encode)]
  have hA (j : Fin 7) : field j args = a j := hF j a
  have hIndex : phase (selectInput args) = unary (if tr.length < sourceRounds then 0 else if tr.length < terminalFirst then 1 else 2) := by
    dsimp only [selectInput]
    rw [show field 5 args = view from hA 5,hc V x tape tr,hA 0,hA 1]
    exact hp ![tr.length,sourceRounds,terminalFirst]
  have hEdge' : edgeInput args = rspPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape view plans := by
    dsimp only [edgeInput]
    rw [hA 0,hA 2,hA 3,hA 4,hA 5,hA 6]
    rfl
  have hLast' : last args = (terminal args).take 2 := by
    change take (tup [two args,terminal args]) = _
    rw [show two args = unary 2 by simp [two,StringTransducers.rewriteBits],ht]
  change select (tup [phase (selectInput args),choices args]) = _
  dsimp only [choices]
  rw [hIndex,show field 5 args = view from hA 5,hEdge',hLast']
  split
  · exact hs _ 0 (by change 0 < 3; decide)
  · split
    · exact hs _ 1 (by change 1 < 3; decide)
    · exact hs _ 2 (by change 2 < 3; decide)

end QSampVerif.HNTest
