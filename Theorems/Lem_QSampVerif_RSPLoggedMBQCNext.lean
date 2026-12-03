import Theorems.Lem_QSampVerif_RSPLoggedMBQCReplay
import Theorems.Lem_QSampVerif_RSPNativeWindowFrontReplay

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript MBQCPadWord UnaryTupleArithmetic

/-- The clock chooses between the original edge message and its two-bit
terminal downgrade. The supplied view only needs later raw replies. -/
def rspLoggedMBQCNextInput (sourceRounds clock : ℕ) (keyTape maskTape view : Str)
    (plans : List MBQCCopyPlan) (log : RSPAttemptLog) : Str :=
  let first := sourceRounds+mbqcPlanEdgeRounds plans
  let m := mbqcPlanVertices plans
  tup [unary clock,unary first,
    rspLoggedPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape view plans log,
    rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape view plans log]

private theorem rspLoggedMBQCDispatch_polytime {edge terminal : Str → Str}
    (hEdge : PolyTimeComputable edge) (hTerminal : PolyTimeComputable terminal) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ clock first edgeInput terminalInput,
      f (tup [unary clock,unary first,edgeInput,terminalInput]) =
        if clock < first then edge edgeInput else (terminal terminalInput).take 2 := by
  obtain ⟨select,hSelect,hs⟩ := unaryTupleLookup_polytime
  obtain ⟨take,hTake,ht⟩ := takePrefix_polytime
  obtain ⟨phase,hPhase,hp⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let clockInput (w : Str) := tup [field 0 w,field 1 w]
  let two := StringTransducers.rewriteBits (unary 2) [] (fun _ => [])
  have hTwo : PolyTimeComputable two := StringTransducers.rewriteBits_polytime ..
  let tail (w : Str) := take (tup [two w,terminal (field 3 w)])
  have hTail : PolyTimeComputable tail := hTake.comp (hTwo.tup2 (hTerminal.comp (hField 3)))
  let choices (w : Str) := tup [edge (field 2 w),tail w]
  have hChoices : PolyTimeComputable choices := (hEdge.comp (hField 2)).tup2 hTail
  refine ⟨fun w => select (tup [phase (clockInput w),choices w]),
    hSelect.comp ((hPhase.comp ((hField 0).tup2 (hField 1))).tup2 hChoices),?_⟩
  intro clock first edgeInput terminalInput
  let a : Fin 4 → Str := ![unary clock,unary first,edgeInput,terminalInput]
  let w := tup (List.ofFn a)
  have hAt (j : Fin 4) : field j w = a j := hF j a
  have hPhase' : phase (clockInput w) = unary (if clock < first then 0 else 1) := by
    unfold clockInput
    rw [hAt 0,hAt 1]
    exact hp ![clock,first]
  have hTail' : tail w = (terminal terminalInput).take 2 := by
    unfold tail
    rw [hAt 3,show two w = unary 2 by simp [two,StringTransducers.rewriteBits],ht]
    rfl
  change select (tup [phase (clockInput w),choices w]) = _
  unfold choices
  rw [hPhase',hAt 2,hTail']
  split
  · exact hs _ 0 (by change 0 < 2; decide)
  · exact hs _ 1 (by change 1 < 2; decide)

/-- The logged bounded-stack controller produces the actual native
preparation message on any report-only view with the original clock and
clipped later replies. The plaintext source labels are supplied by the
logged instrument and no source ciphertext is parsed here. -/
theorem rspLoggedMBQCNext_exact {S : QFHEScheme} :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {setup : Str → Str} (V : ClassicalVerifier) (x tape privateTape keyTape maskTape : Str)
        (tr reportOnly : Transcript) (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan) (msg : Str),
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let first := sourceRounds+mbqcPlanEdgeRounds plans
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
        RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceRounds p plans msg →
        p.Valid → setup (V.view x tape (tr.take sourceRounds)) = p.encode →
        p.modes.length ≤ log.retained.length → mbqcPlanVertices plans ≤ log.retained.length →
        p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
        (∀ plan ∈ plans, plan.Valid) →
        sourceRounds ≤ tr.length → tr.length < first+(copies.map MBQCVerifierCopy.terminalRounds).sum →
        reportOnly.length = tr.length →
        (∀ j ≥ sourceRounds, ((reportOnly.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
          ((tr.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
        f (rspLoggedMBQCNextInput sourceRounds reportOnly.length keyTape maskTape
          (V.view x privateTape reportOnly) plans log) = msg := by
  obtain ⟨edge,hEdge,he⟩ := rspLoggedSweepNext_polytime
  obtain ⟨terminal,hTerminal,ht⟩ := rspLoggedTerminalRecord_polytime
  obtain ⟨f,hf,hf'⟩ := rspLoggedMBQCDispatch_polytime hEdge hTerminal
  refine ⟨f,hf,?_⟩
  intro setup V x tape privateTape keyTape maskTape tr reportOnly sourceRounds p plans msg copies first log
    hSpec hValid hSetup hKept hEnough hModes hPlans hFirst hEnd hLength hRaw
  let m := mbqcPlanVertices plans
  let key := rspMBQCKeyList log m keyTape
  let edgeArg := rspLoggedPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape
    (V.view x privateTape reportOnly) plans log
  let terminalArg := rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape
    (V.view x privateTape reportOnly) plans log
  change f (tup [unary reportOnly.length,unary first,edgeArg,terminalArg]) = _
  rw [hf']
  have hReplay (i : Fin copies.length) : let q := copies[i];
      q.layout.replay q.choice key maskTape V x reportOnly = q.layout.replay q.choice key maskTape V x tr := by
    exact mbqcVerifierCopies_replay_eq_of_suffix sourceRounds plans key maskTape V x reportOnly tr hRaw i
  obtain ⟨hEdgeMsg,hTerminalMsg⟩ := (hSpec hValid).2 hSetup hKept hModes hPlans
  by_cases hEarly : tr.length < first
  · rw [if_pos (hLength.trans_lt hEarly)]
    obtain ⟨i,e,hIndex,hAt,hMsg⟩ := hEdgeMsg hFirst hEarly
    have hStart : sourceRounds ≤ reportOnly.length := hLength.symm ▸ hFirst
    have hi : (mbqcCopyAtRound (copies.map MBQCVerifierCopy.rounds) (reportOnly.length-sourceRounds)).1 = i.val := by
      rwa [hLength]
    have hAt' : (brickworkEdges copies[i].layout.rows copies[i].layout.columns)[
        (mbqcCopyAtRound (copies.map MBQCVerifierCopy.rounds) (reportOnly.length-sourceRounds)).2]? = some e := by
      rwa [hLength]
    change edge edgeArg = _
    rw [he V x privateTape keyTape maskTape reportOnly sourceRounds plans log i e hEnough hPlans hStart hi hAt',
      hReplay i]
    exact hMsg.symm
  · rw [if_neg (hLength ▸ hEarly)]
    have hEarlier : first ≤ tr.length := Nat.le_of_not_gt hEarly
    have hWithin : tr.length-first < (copies.map MBQCVerifierCopy.terminalRounds).sum := by omega
    obtain ⟨i,row,hIndex,hMsg⟩ := hTerminalMsg hEarlier hWithin
    obtain ⟨j,col,hIndex',hRec⟩ := ht V x privateTape keyTape maskTape reportOnly sourceRounds plans log hEnough
      (hLength.symm ▸ hEarlier) (by rwa [hLength])
    change mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) (reportOnly.length-first) = (j.val,col) at hIndex'
    rw [hLength] at hIndex'
    obtain ⟨hj,hc⟩ := Prod.mk.inj (hIndex'.symm.trans hIndex)
    have hj' : j = i := Fin.ext hj
    subst j
    subst col
    dsimp only at hMsg hRec
    change (terminal terminalArg).take 2 = _
    let q := copies[i]
    let k : Key := (q.layout.replay q.choice key maskTape V x tr).outputKey q.layout.columns row
    let answer := List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2)))
    have hm : msg = answer := hMsg
    have hTake (b : Fin 2 → Bool) (tail : Str) : (List.ofFn b++tail).take 2 = List.ofFn b := by
      simpa only [List.length_ofFn] using (List.take_append_length : List.take (List.ofFn b).length (List.ofFn b++tail) = List.ofFn b)
    rw [hRec,hReplay i,hm]
    exact hTake _ _

end QSampVerif.HNTest
