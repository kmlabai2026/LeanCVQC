import Theorems.Lem_QSampVerif_RSPPreparedMBQCView
import Theorems.Lem_QSampVerif_MBQCVerifierPlans

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

def rspMBQCKeyList (log : RSPAttemptLog) (m : ℕ) (tape : Str) : List Key :=
  (List.range m).map fun i => rspInitialPadKeyOfCoins
    ((log.retained.reverse.map rspComputationLabel).getD i (.computational false)) (rspInitialPadSeedAt tape i)

def rspPreparedMBQCInput (sourceRounds first m : ℕ) (keyTape maskTape view : Str) (plans : List MBQCCopyPlan) : Str :=
  tup [unary sourceRounds,unary first,unary m,keyTape,maskTape,view,tup (plans.map MBQCCopyPlan.encode)]

/-- Build one private replay input for the edge, terminal, and trap phases.
The first source rounds of the unchanged transcript determine the initial keys. -/
theorem rspPreparedMBQCInput_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds first m : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let past := tr.take sourceRounds
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        setup (V.view x tape past) = p.encode → p.Valid → m ≤ p.modes.length → p.modes.length ≤ log.retained.length →
        f (rspPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans) =
          mbqcSweepInput first (mbqcVerifierCopies 0 0 sourceRounds plans) (rspMBQCKeyList log m keyTape)
            maskTape (V.view x tape tr) (mbqcPlanModeTable plans) := by
  obtain ⟨keys,hKeys,hk⟩ := rspMBQCKeysFromView_polytime hS hSetup
  obtain ⟨copies,hCopies,hc⟩ := mbqcVerifierCopies_polytime
  obtain ⟨modes,hModes,hm⟩ := mbqcPlanModeTable_polytime
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let keyInput (w : Str) := tup [field 0 w,field 2 w,field 3 w,field 5 w]
  have hKeyInput : PolyTimeComputable keyInput := by
    apply tuple_polytime [field 0,field 2,field 3,field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> apply hField
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let copiesInput (w : Str) := tup [zero w,zero w,field 0 w,field 6 w]
  have hCopiesInput : PolyTimeComputable copiesInput := by
    apply tuple_polytime [zero,zero,field 0,field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hZero
    · exact hZero
    · exact hField 0
    · exact hField 6
  let f (w : Str) := tup [field 1 w,copies (copiesInput w),keys (keyInput w),field 4 w,field 5 w,modes (field 6 w)]
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [field 1,copies ∘ copiesInput,keys ∘ keyInput,field 4,field 5,modes ∘ field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hCopies.comp hCopiesInput
    · exact hKeys.comp hKeyInput
    · exact hField 4
    · exact hField 5
    · exact hModes.comp (hField 6)
  refine ⟨f,hf,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds first m p plans past log hp hValid hM hKept
  let view := V.view x tape tr
  let encoded := tup (plans.map MBQCCopyPlan.encode)
  let a : Fin 7 → Str := ![unary sourceRounds,unary first,unary m,keyTape,maskTape,view,encoded]
  let w := tup (List.ofFn a)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have hKeysEq : keys (keyInput w) = tup ((rspMBQCKeyList log m keyTape).map word) := by
    dsimp only [keyInput]
    rw [hA 0,hA 2,hA 3,hA 5]
    change keys (tup [unary sourceRounds,unary m,keyTape,view]) = _
    rw [hk V x tape keyTape tr sourceRounds m p hp hValid hM hKept]
    simp only [rspMBQCKeyList,rspInitialPadKeysWord,List.map_map,Function.comp_def]
    rfl
  have hCopiesEq : copies (copiesInput w) = tup ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.code) := by
    dsimp only [copiesInput]
    rw [hA 0,hA 6,show zero w = unary 0 by simp [zero,StringTransducers.rewriteBits]]
    exact hc 0 0 sourceRounds plans
  change f w = _
  dsimp only [f,mbqcSweepInput]
  rw [hA 1,hCopiesEq,hKeysEq,hA 4,hA 5,hA 6]
  change tup [unary first,tup ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.code),
    tup ((rspMBQCKeyList log m keyTape).map word),maskTape,view,modes encoded] = _
  rw [hm]

end QSampVerif.HNTest
