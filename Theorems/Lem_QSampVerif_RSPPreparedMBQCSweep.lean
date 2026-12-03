import Theorems.Lem_QSampVerif_RSPPreparedMBQCView
import Theorems.Lem_QSampVerif_MBQCVerifierPlans

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

def rspMBQCKeyList (log : RSPAttemptLog) (m : ℕ) (tape : Str) : List Key :=
  (List.range m).map fun i => rspInitialPadKeyOfCoins
    ((log.retained.reverse.map rspComputationLabel).getD i (.computational false)) (rspInitialPadSeedAt tape i)

private theorem planAreaAt_le (plans : List MBQCCopyPlan) (i : ℕ) (hi : i < plans.length) :
    (((plans.take i).map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices).sum + plans[i].vertexCount ≤
      ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices).sum := by
  let rest := plans.drop (i+1)
  have hPlans : plans.take i ++ plans[i] :: rest = plans := by
    dsimp only [rest]
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  conv_rhs => rw [← hPlans]
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  have hArea : plans[i].vertexCount = (MBQCCopyPlan.dimensions plans[i]).vertices := rfl
  rw [hArea]
  omega

/-- Once the source has the required retained prefix, run a literal MBQC
message on the same clipped verifier view and from the same private plan.
The retained descriptions are recovered from the actual encrypted replies. -/
theorem rspPreparedSweepNext_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let m := ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices).sum
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let sizes := copies.map MBQCVerifierCopy.rounds
        let past := tr.take sourceRounds
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        let keys := rspMBQCKeyList log m keyTape
        ∀ (i : Fin copies.length) (e : BrickworkEdge),
          setup (V.view x tape past) = p.encode → p.Valid → p.modes.length ≤ log.retained.length →
          p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
          (∀ q ∈ plans, q.Valid) → sourceRounds ≤ tr.length →
          (mbqcCopyAtRound sizes (tr.length-sourceRounds)).1 = i.val →
          (brickworkEdges copies[i].layout.rows copies[i].layout.columns)[(mbqcCopyAtRound sizes (tr.length-sourceRounds)).2]? = some e →
          f (tup [unary sourceRounds,unary m,keyTape,maskTape,V.view x tape tr,tup (plans.map MBQCCopyPlan.encode)]) =
            (copies[i].layout.replay copies[i].choice keys maskTape V x tr).edgeMessage e := by
  obtain ⟨keys,hKeys,hk⟩ := rspMBQCKeysFromView_polytime hS hSetup
  obtain ⟨copies,hCopies,hc⟩ := mbqcVerifierCopies_polytime
  obtain ⟨modes,hModes,hm⟩ := mbqcPlanModeTable_polytime
  obtain ⟨run,hRun,hr⟩ := mbqcSweepNext_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let keyInput (w : Str) := tup [field 0 w,field 1 w,field 2 w,field 4 w]
  have hKeyInput : PolyTimeComputable keyInput := by
    apply UnaryTupleArithmetic.tuple_polytime [field 0,field 1,field 2,field 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> apply hField
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let copiesInput (w : Str) := tup [zero w,zero w,field 0 w,field 5 w]
  have hCopiesInput : PolyTimeComputable copiesInput := by
    apply UnaryTupleArithmetic.tuple_polytime [zero,zero,field 0,field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hZero
    · exact hZero
    · exact hField 0
    · exact hField 5
  let input (w : Str) := tup [field 0 w,copies (copiesInput w),keys (keyInput w),field 3 w,field 4 w,modes (field 5 w)]
  have hInput : PolyTimeComputable input := by
    apply UnaryTupleArithmetic.tuple_polytime [field 0,copies ∘ copiesInput,keys ∘ keyInput,field 3,field 4,modes ∘ field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hCopies.comp hCopiesInput
    · exact hKeys.comp hKeyInput
    · exact hField 3
    · exact hField 4
    · exact hModes.comp (hField 5)
  refine ⟨run ∘ input,hRun.comp hInput,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds p plans m cs sizes past log ks i e hp hValid hKept hSetupModes hPlan hFirst hIndex hAt
  let view := V.view x tape tr
  let encoded := tup (plans.map MBQCCopyPlan.encode)
  let a : Fin 6 → Str := ![unary sourceRounds,unary m,keyTape,maskTape,view,encoded]
  let w := tup (List.ofFn a)
  have hA (j : Fin 6) : field j w = a j := hF j a
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
    rw [mbqcSourceModes_width]
    simp only [m,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hm' : m ≤ p.modes.length := by
    rw [hSetupModes,rspPaddedModes_length,hArea]
    exact (le_max_right p.defect m).trans (rspGridSide_least _).1
  have hKeysEq : keys (keyInput w) = tup (ks.map word) := by
    dsimp only [keyInput]
    rw [hA 0,hA 1,hA 2,hA 4]
    change keys (tup [unary sourceRounds,unary m,keyTape,view]) = _
    rw [hk V x tape keyTape tr sourceRounds m p hp hValid hm' hKept]
    simp only [rspMBQCKeyList,rspInitialPadKeysWord,ks,List.map_map,Function.comp_def]
    rfl
  have hCopiesEq : copies (copiesInput w) = tup (cs.map MBQCVerifierCopy.code) := by
    dsimp only [copiesInput]
    rw [hA 0,hA 5,show zero w = unary 0 by simp [zero,StringTransducers.rewriteBits]]
    exact hc 0 0 sourceRounds plans
  have hi : i.val < plans.length := by simpa only [cs,mbqcVerifierCopies_length] using i.isLt
  let j : Fin plans.length := ⟨i.val,hi⟩
  let chosen := plans[j]
  let before := (plans.take i.val).map MBQCCopyPlan.dimensions
  let earlier := (before.map MBQCDimensions.vertices).sum
  let spent := (before.map MBQCDimensions.edgeRounds).sum
  have hChosen : cs[i] = ⟨⟨chosen.shape.rows,chosen.shape.columns,earlier,earlier,sourceRounds+spent⟩,chosen.choice⟩ := by
    change (mbqcVerifierCopies 0 0 sourceRounds plans)[i.val] = _
    rw [mbqcVerifierCopies_at 0 0 sourceRounds plans i.val hi]
    simp only [Nat.zero_add]
    rfl
  let L := cs[i].layout
  let choice := cs[i].choice
  have hLen : L.firstVertex+L.columns*L.rows ≤ ks.length := by
    change cs[i].layout.firstVertex+cs[i].layout.columns*cs[i].layout.rows ≤ _
    rw [hChosen]
    change earlier+chosen.vertexCount ≤ ks.length
    have hK : ks.length = m := by simp [ks,rspMBQCKeyList]
    rw [hK]
    exact planAreaAt_le plans i.val hi
  have hModesEq (r : ℕ) (hR : r < L.rows) (c : ℕ) (hC : c+1 < L.columns) :
      ∃ h : MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex < (mbqcPlanModeTable plans).length,
        (mbqcPlanModeTable plans)[MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex] = List.ofFn (choice.mode r c).bits := by
    have hRow : r < chosen.shape.rows := by simpa only [L,hChosen] using hR
    have hCol : c < chosen.shape.columns := by have h := hC; rw [show L.columns = chosen.shape.columns by simp [L,hChosen]] at h; omega
    have h := mbqcPlanModeTable_at plans hPlan j r c hRow hCol
    have hI : MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex =
        ((plans.take j.val).map MBQCCopyPlan.vertexCount).sum+c*chosen.shape.rows+r := by
      dsimp only [L,MBQCCopyLayout.vertexIndex,earlier,before]
      rw [hChosen]
      simp only [earlier,before,List.map_map,Function.comp_def,j]
      rfl
    rw [hI,show choice = chosen.choice by simp [choice,hChosen]]
    exact List.getElem?_eq_some_iff.mp h
  have hDuration (n : ℕ) : (sizes.take n).sum = (((plans.take n).map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds).sum := by
    have hSame : sizes = (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds := by
      apply List.ext_getElem
      · simp [sizes,cs]
      · intro n hLeft _
        have hn : n < plans.length := by simpa only [sizes,List.length_map,cs,mbqcVerifierCopies_length] using hLeft
        simp only [sizes,List.getElem_map,cs]
        rw [mbqcVerifierCopies_at _ _ _ _ _ hn]
        rfl
    rw [hSame]
    simp only [List.map_take]
  have hStart : L.firstRound = sourceRounds + (sizes.take i.val).sum := by
    change cs[i].layout.firstRound = _
    rw [hChosen,hDuration]
  change run (input w) = _
  have hInputEq : input w = mbqcSweepInput sourceRounds cs ks maskTape view (mbqcPlanModeTable plans) := by
    dsimp only [input,mbqcSweepInput]
    rw [hCopiesEq,hKeysEq,hA 0,hA 3,hA 4,hA 5]
    change tup [unary sourceRounds,tup (cs.map MBQCVerifierCopy.code),tup (ks.map word),maskTape,view,modes encoded] = _
    rw [hm]
  rw [hInputEq]
  exact hr sourceRounds cs ks maskTape V x tape tr (mbqcPlanModeTable plans) i e hFirst hIndex hStart hAt hLen hModesEq

end QSampVerif.HNTest
