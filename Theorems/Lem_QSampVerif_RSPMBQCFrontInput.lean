import Theorems.Lem_QSampVerif_MBQCPrivateTape
import Theorems.Lem_QSampVerif_RSPPreparedMBQCInput
import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Public geometry determines the edge and downgrade boundary. The
private plan and its separate key and mask tapes stay inside the view. -/
theorem rspMBQCFrontInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (sourceRounds sourceBits : ℕ)
      (plans : List MBQCCopyPlan),
      let ds := plans.map MBQCCopyPlan.dimensions
      let m := mbqcPlanVertices plans
      let view := V.view x tape tr
      f (tup [unary sourceRounds,unary sourceBits,tup (ds.map MBQCDimensions.code),tup (plans.map MBQCCopyPlan.encode),view]) =
        rspPreparedMBQCInput sourceRounds (sourceRounds+mbqcPlanEdgeRounds plans) m
          (mbqcKeyTape tape sourceBits m) (mbqcMaskTape tape sourceBits m) view plans := by
  obtain ⟨measure,hMeasure,hm⟩ := mbqcCopyTotals_polytime
  obtain ⟨sourceTape,hSourceTape,ht⟩ := tupField_polytime (1 : Fin 3)
  obtain ⟨tapes,hTapes,hTs⟩ := mbqcPrivateTape_polytime
  obtain ⟨addRounds,hAddRounds,ha⟩ := add (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose count hCount hC using (fun j : Fin 4 => tupField_polytime j)
  choose key hKey hK using (fun j : Fin 2 => tupField_polytime j)
  let size (j : Fin 4) := count j ∘ measure ∘ field 2
  have hSize (j : Fin 4) : PolyTimeComputable (size j) := (hCount j).comp (hMeasure.comp (hField 2))
  let first (w : Str) := addRounds (tup [field 0 w,size 1 w])
  have hFirst : PolyTimeComputable first := hAddRounds.comp ((hField 0).tup2 (hSize 1))
  let tapeInput (w : Str) := tup [field 1 w,size 0 w,sourceTape (field 4 w)]
  have hTapeInput : PolyTimeComputable tapeInput := by
    apply tuple_polytime [field 1,size 0,sourceTape ∘ field 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 1
    · exact hSize 0
    · exact hSourceTape.comp (hField 4)
  let privateTapes (j : Fin 2) := key j ∘ tapes ∘ tapeInput
  have hPrivateTapes (j : Fin 2) : PolyTimeComputable (privateTapes j) := (hKey j).comp (hTapes.comp hTapeInput)
  let f (w : Str) := tup [field 0 w,first w,size 0 w,privateTapes 0 w,privateTapes 1 w,field 4 w,field 3 w]
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [field 0,first,size 0,privateTapes 0,privateTapes 1,field 4,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hFirst
    · exact hSize 0
    · exact hPrivateTapes 0
    · exact hPrivateTapes 1
    · exact hField 4
    · exact hField 3
  refine ⟨f,hf,?_⟩
  intro V x tape tr sourceRounds sourceBits plans ds m view
  let a : Fin 5 → Str := ![unary sourceRounds,unary sourceBits,tup (ds.map MBQCDimensions.code),
    tup (plans.map MBQCCopyPlan.encode),view]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  let d : Fin 4 → Str := ![unary m,unary (mbqcPlanEdgeRounds plans),unary ((ds.map MBQCDimensions.terminalRounds).sum),
    unary ((ds.map MBQCDimensions.coreWidth).sum)]
  have hS (j : Fin 4) : size j w = d j := by
    change count j (measure (field 2 w)) = _
    rw [show field 2 w = tup (ds.map MBQCDimensions.code) from hA 2,hm ds]
    exact hC j d
  have hStart : first w = unary (sourceRounds+mbqcPlanEdgeRounds plans) := by
    dsimp only [first]
    rw [hA 0,hS 1]
    exact ha ![sourceRounds,mbqcPlanEdgeRounds plans]
  have hTape : sourceTape (field 4 w) = tape := by
    rw [show field 4 w = view from hA 4]
    exact ht ![x,tape,tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])]
  let keys := mbqcKeyTape tape sourceBits m
  let masks := mbqcMaskTape tape sourceBits m
  have hTapes' (j : Fin 2) : privateTapes j w = (![keys,masks] : Fin 2 → Str) j := by
    change key j (tapes (tapeInput w)) = _
    dsimp only [tapeInput]
    rw [hA 1,hS 0,hTape]
    change key j (tapes (tup [unary sourceBits,unary m,tape])) = _
    rw [hTs sourceBits m tape]
    exact hK j ![keys,masks]
  change f w = _
  dsimp only [f,rspPreparedMBQCInput]
  rw [hA 0,hStart,hS 0,hTapes' 0,hTapes' 1,hA 4,hA 3]
  rfl

end QSampVerif.HNTest
