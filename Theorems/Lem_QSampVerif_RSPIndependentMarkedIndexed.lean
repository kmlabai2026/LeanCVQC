import Theorems.Lem_QSampVerif_RSPIndependentForcedCompiler
import Theorems.Lem_QSampVerif_RSPMarkedDefectPayload

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def independentMarkedIndexedInput (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (policy : SourceSubstitution SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape, unary (markedPreparationChoice policy).val, List.ofFn fresh]

def independentMarkedFirstQuestion (A : RSPAttemptRequest) (reference : Question 9)
    (policy : SourceSubstitution SourceDefectFamily) (fresh : Fin 8 → Axis) : Question 9 :=
  match A with
  | .test t => t.first
  | .prepare W => independentMarkedQuestion reference (markedPreparationChoice policy) W fresh

def independentMarkedDiagnosticAxes (A : RSPAttemptRequest) (policy : SourceSubstitution SourceDefectFamily)
    (fresh : Fin 8 → Axis) : Str :=
  match A with
  | .test _ => []
  | .prepare W => markedDefectAxesCode (independentMarkedAxes (markedPreparationChoice policy) W fresh)

theorem independentMarkedFirstQuestion_real (A : RSPAttemptRequest) (reference : Question 9)
    (fresh : Fin 8 → Axis) : independentMarkedFirstQuestion A reference .real fresh = A.first := by
  cases A <;> rfl

theorem independentMarkedFirstQuestion_ideal (W : SourceAxisRequest) (reference : Question 9)
    (fresh : Fin 8 → Axis) : independentMarkedFirstQuestion (.prepare W) reference .ideal fresh = reference := rfl

private theorem independentMarkedModeIndex_val (mode : RSPComputationMode) (c : Fin 4) :
    (markedModeIndex (mode,c)).val = 4 * mode.codeBit.toNat + c.val := by
  have h : (finTwoEquiv.symm mode.codeBit).val = mode.codeBit.toNat := by cases mode <;> rfl
  change c.val + 4 * (finTwoEquiv.symm mode.codeBit).val = _
  rw [h,Nat.add_comm]

/-- Per original attempt, emit the framed first question, its private
diagnosis axes, and the original second message. Tests do not consult
the new axis field. -/
theorem independentMarkedIndexedCodes_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (policy : SourceSubstitution SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        let A := rspIndexedRequest C₀ d modes coins i
        let a := sampleRSPTagAxes bits fresh
        f (independentMarkedIndexedInput C₀ d κ L bits i modes tape policy fresh) =
          tup [tup [(independentMarkedFirstQuestion A reference policy a).fixedCode (Question.frameWidth 9),
            independentMarkedDiagnosticAxes A policy a], A.secondMessage] := by
  obtain ⟨codes, hCodes, hCode⟩ := rspIndexedRequestCodes_polytime hS
  obtain ⟨ordinal, hOrdinal, hOrd⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨coins, hCoins, hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨prep, hPrep, hPrepare⟩ := independentMarkedPreparationCodes_polytime reference
  obtain ⟨isKeep, hIsKeep, hIs⟩ := min (constant 1) (argument (0 : Fin 1))
  obtain ⟨mode, hMode, hModeVal⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pairField hPairField hPF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨coinTag, hCoinTag, hTag⟩ := tupField_polytime (2 : Fin 6)
  let ordinary := codes ∘ field 0
  let ordinalInput := selfDelim ∘ ordinal ∘ field 0
  have hOrdinalInput : PolyTimeComputable ordinalInput :=
    StringTransducers.selfDelim_polytime.comp (hOrdinal.comp (hField 0))
  let branch := isKeep ∘ ordinalInput
  have hBranch : PolyTimeComputable branch := hIsKeep.comp hOrdinalInput
  let rawTags := coinTag ∘ coins ∘ pairField 0 ∘ field 0
  have hRawTags : PolyTimeComputable rawTags := hCoinTag.comp (hCoins.comp ((hPairField 0).comp (hField 0)))
  let kept (w : Str) := prep (tup [mode (ordinalInput w),tup [field 1 w,tup [rawTags w,field 2 w]]])
  have hKept : PolyTimeComputable kept :=
    hPrep.comp ((hMode.comp hOrdinalInput).tup2 ((hField 1).tup2 (hRawTags.tup2 (hField 2))))
  let empty : Str → Str := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have hEmptyVal (w : Str) : empty w = [] := by simp [empty,StringTransducers.rewriteBits]
  let p : Fin 2 → Str → Str := fun b => if b = 0 then fun w => tup [pairField 0 (ordinary w),empty w] else kept
  have hP (i : Fin 2) : PolyTimeComputable (p i) := by
    unfold p
    split
    · exact ((hPairField 0).comp (hCodes.comp (hField 0))).tup2 hEmpty
    · exact hKept
  obtain ⟨choose, hChoose, hChosen⟩ := finiteProgramChoice_polytime p hP
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [choose (tup [branch w,w]),pairField 1 (ordinary w)],
    (hChoose.comp (hBranch.tup2 hId)).tup2 ((hPairField 1).comp (hCodes.comp (hField 0))), ?_⟩
  intro C₀ d κ L bits i modes tape policy fresh hC hd hK
  let cs := fun j => rspAttemptCoinsAt S κ L bits j tape
  let A := rspIndexedRequest C₀ d modes cs i
  let nKeep := (rspKeptIndices (rspIndexedChoice C₀ modes.length d cs) modes.length i).length
  let modeNow := modes.getD nKeep .computational
  let eqNow := bitsEquivFin 2 (cs i).equatorial
  let go := rspIndexedChoice C₀ modes.length d cs i
  let idx := (rspIndexedCodeIndex C₀ d modes cs i).val
  let source := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let packet := independentMarkedIndexedInput C₀ d κ L bits i modes tape policy fresh
  let row := tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i]
  let j := markedPreparationChoice policy
  let a := sampleRSPTagAxes bits fresh
  let inputs : Fin 3 → Str := ![source,unary j.val,List.ofFn fresh]
  have hOld : field 0 packet = source := hF 0 inputs
  have hChoice : field 1 packet = unary j.val := hF 1 inputs
  have hFresh : field 2 packet = List.ofFn fresh := hF 2 inputs
  have hRow : pairField 0 source = row := hPF 0 ![row,rspModeWord modes]
  have hOldCodes : ordinary packet = tup [A.first.fixedCode (Question.frameWidth 9),A.secondMessage] := by
    change codes (field 0 packet) = _
    rw [hOld]
    exact hCode _ _ _ _ _ _ _ _ hC hd hK
  have hOrdinalEq : ordinalInput packet = input (![idx] : Fin 1 → ℕ) := by
    change selfDelim (ordinal (field 0 packet)) = _
    rw [hOld,hOrd _ _ _ _ _ _ _ _ hC hd hK]
    change selfDelim (unary idx) = _
    simp [input,tup]
  have hIdx : idx = if go then (markedModeIndex (modeNow,eqNow)).val + 1 else 0 := by
    change (rspRequestCodeIndex go modeNow eqNow).val = _
    rw [rspRequestCodeIndex_value,independentMarkedModeIndex_val]
    cases go
    · simp
    · simp
      omega
  have hBranchEq : branch packet = unary (finTwoEquiv.symm go).val := by
    change isKeep (ordinalInput packet) = _
    rw [hOrdinalEq,hIs]
    change unary (min 1 idx) = _
    rw [hIdx]
    cases go
    · rfl
    · have h : 1 ≤ (markedModeIndex (modeNow,eqNow)).val + 1 := by omega
      rw [if_pos rfl,min_eq_left h]
      rfl
  have hRaw : rawTags packet = List.ofFn (cs i).tags := by
    dsimp only [rawTags,Function.comp_apply]
    rw [hOld,hRow,hCoin C₀ modes.length d κ L bits i tape,RSPAttemptCoins.encode_fields]
    exact hTag (cs i).fields
  have hRequest : A = if go then .prepare (rspPreparationAxes modeNow eqNow (sampleRSPTagAxes bits (cs i).tags))
      else .test (sourceTrial (sampleSourceCoins (bits + 120) (cs i).test)) := rfl
  have hSecond : pairField 1 (ordinary packet) = A.secondMessage := by
    rw [hOldCodes]
    exact hPF 1 ![A.first.fixedCode (Question.frameWidth 9), A.secondMessage]
  change tup [choose (tup [branch packet,packet]),pairField 1 (ordinary packet)] = _
  rw [hBranchEq,hChosen,hSecond]
  apply congrArg (fun clause => tup [clause,A.secondMessage])
  change p (finTwoEquiv.symm go) packet = tup [(independentMarkedFirstQuestion A reference policy a).fixedCode _,
    independentMarkedDiagnosticAxes A policy a]
  by_cases hgo : go = true
  · rw [hRequest,if_pos hgo]
    have hModeEq : mode (ordinalInput packet) = unary (markedModeIndex (modeNow,eqNow)).val := by
      rw [hOrdinalEq,hModeVal]
      change unary (idx - 1) = _
      rw [hIdx,if_pos hgo,Nat.add_sub_cancel]
    rw [hgo]
    change kept packet = _
    dsimp only [kept]
    rw [hModeEq,hChoice,hRaw,hFresh]
    exact hPrepare modeNow eqNow j bits (cs i).tags fresh
  · have hg : go = false := Bool.eq_false_iff.mpr hgo
    rw [hg]
    change tup [pairField 0 (ordinary packet),empty packet] = _
    rw [hOldCodes,hEmptyVal]
    have hFirst : pairField 0 (tup [A.first.fixedCode (Question.frameWidth 9),A.secondMessage]) =
        A.first.fixedCode (Question.frameWidth 9) :=
      hPF 0 ![A.first.fixedCode (Question.frameWidth 9),A.secondMessage]
    rw [hFirst,hRequest,if_neg hgo]
    rfl

end QSampVerif.HNTest
