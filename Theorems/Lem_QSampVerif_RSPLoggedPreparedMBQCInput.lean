import Theorems.Lem_QSampVerif_RSPPreparedMBQCInput

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

/-- Private preparation input after source reporting. The grouped labels
are supplied directly, so subsequent commands need no source secret key. -/
def rspLoggedPreparedMBQCInput (sourceRounds first m : ℕ) (keyTape maskTape view : Str)
    (plans : List MBQCCopyPlan) (log : RSPAttemptLog) : Str :=
  tup [unary sourceRounds,unary first,unary m,keyTape,maskTape,view,tup (plans.map MBQCCopyPlan.encode),
    tup ((log.retained.reverse.map rspComputationLabel).map RSPComputationLabel.encode)]

/-- Compile the same MBQC sweep input from the retained label list, with
the original order, addresses, one-time pads, and clipped sweep records. -/
theorem rspLoggedPreparedMBQCInput_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds first m : ℕ) (plans : List MBQCCopyPlan) (log : RSPAttemptLog),
        m ≤ log.retained.length →
        f (rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans log) =
          mbqcSweepInput first (mbqcVerifierCopies 0 0 sourceRounds plans) (rspMBQCKeyList log m keyTape)
            maskTape (V.view x tape tr) (mbqcPlanModeTable plans) := by
  obtain ⟨keys,hKeys,hk⟩ := rspInitialPadKeysWord_polytime
  obtain ⟨copies,hCopies,hc⟩ := mbqcVerifierCopies_polytime
  obtain ⟨modes,hModes,hm⟩ := mbqcPlanModeTable_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let keyArgs (w : Str) := tup [tup [field 7 w,field 3 w],field 2 w]
  have hKeyArgs : PolyTimeComputable keyArgs := (hField 7).tup2 (hField 3) |>.tup2 (hField 2)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let copyArgs (w : Str) := tup [zero w,zero w,field 0 w,field 6 w]
  have hCopyArgs : PolyTimeComputable copyArgs := by
    apply tuple_polytime [zero,zero,field 0,field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hZero
    · exact hZero
    · exact hField 0
    · exact hField 6
  let f (w : Str) := tup [field 1 w,copies (copyArgs w),keys (keyArgs w),field 4 w,field 5 w,modes (field 6 w)]
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [field 1,copies ∘ copyArgs,keys ∘ keyArgs,field 4,field 5,modes ∘ field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hCopies.comp hCopyArgs
    · exact hKeys.comp hKeyArgs
    · exact hField 4
    · exact hField 5
    · exact hModes.comp (hField 6)
  refine ⟨f,hf,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds first m plans log hFit
  let view := V.view x tape tr
  let labels := log.retained.reverse.map rspComputationLabel
  let encoded := tup (plans.map MBQCCopyPlan.encode)
  let a : Fin 8 → Str := ![unary sourceRounds,unary first,unary m,keyTape,maskTape,view,encoded,
    tup (labels.map RSPComputationLabel.encode)]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hLen : m ≤ labels.length := by simpa only [labels,List.length_map,List.length_reverse]
  have hKeyEq : keys (keyArgs w) = tup ((rspMBQCKeyList log m keyTape).map word) := by
    unfold keyArgs
    rw [hA 7,hA 3,hA 2]
    change keys (tup [tup [tup (labels.map RSPComputationLabel.encode),keyTape],unary m]) = _
    rw [hk labels m keyTape hLen]
    simp only [rspMBQCKeyList,rspInitialPadKeysWord,List.map_map,Function.comp_def]
    rfl
  have hCopyEq : copies (copyArgs w) = tup ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.code) := by
    unfold copyArgs
    rw [hA 0,hA 6,show zero w = unary 0 by simp [zero,StringTransducers.rewriteBits]]
    exact hc 0 0 sourceRounds plans
  change f w = _
  unfold f mbqcSweepInput
  rw [hA 1,hCopyEq,hKeyEq,hA 4,hA 5,hA 6]
  change tup [unary first,tup ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.code),
    tup ((rspMBQCKeyList log m keyTape).map word),maskTape,view,modes encoded] = _
  rw [hm]

end QSampVerif.HNTest
