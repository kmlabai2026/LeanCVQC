import Theorems.Lem_QSampVerif_RSPMBQCStageDispatch
import Theorems.Lem_QSampVerif_RSPPrivateStage
import Theorems.Lem_QSampVerif_RSPPreparedMBQCSweep
import Theorems.Lem_QSampVerif_RSPPreparedMBQCFinish

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- The chronological message rule for one round of the source and MBQC front. -/
def RSPMBQCFrontNextSpec (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (tr : List (Str × Str)) (sourceRounds : ℕ) (p : RSPPublicSetup)
    (plans : List MBQCCopyPlan) (msg : Str) : Prop :=
  let m := mbqcPlanVertices plans
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let terminalFirst := sourceRounds + mbqcPlanEdgeRounds plans
  let view := V.view x tape tr
  let past := tr.take sourceRounds
  let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
  let keys := rspMBQCKeyList log m keyTape
  p.Valid →
  (tr.length < sourceRounds → setup view = p.encode →
    msg = rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x))) ∧
  (setup (V.view x tape past) = p.encode → p.modes.length ≤ log.retained.length →
    (p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape))) →
    (∀ q ∈ plans, q.Valid) →
    (sourceRounds ≤ tr.length → tr.length < terminalFirst →
      let sizes := copies.map MBQCVerifierCopy.rounds
      ∃ (i : Fin copies.length) (e : BrickworkEdge),
        (mbqcCopyAtRound sizes (tr.length-sourceRounds)).1 = i.val ∧
        (brickworkEdges copies[i].layout.rows copies[i].layout.columns)[(mbqcCopyAtRound sizes (tr.length-sourceRounds)).2]? = some e ∧
        msg = (copies[i].layout.replay copies[i].choice keys maskTape V x tr).edgeMessage e) ∧
    (terminalFirst ≤ tr.length → tr.length-terminalFirst < (copies.map MBQCVerifierCopy.terminalRounds).sum →
      ∃ (i : Fin copies.length) (row : ℕ),
        mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) (tr.length-terminalFirst) = (i.val,row) ∧
        let q := copies[i]
        let k := (q.layout.replay q.choice keys maskTape V x tr).outputKey q.layout.columns row
        msg = List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2)))))

/-- The source, brickwork edge sweep, and Pauli downgrade share one
polynomial-time next-message program on the verifier's clipped view. -/
theorem rspMBQCFrontNext_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let m := mbqcPlanVertices plans
        let terminalFirst := sourceRounds + mbqcPlanEdgeRounds plans
        let view := V.view x tape tr
        let msg := f (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans)
        RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceRounds p plans msg := by
  obtain ⟨source,hSource,hs⟩ := rspPrivateStageNext_polytime hS hSetup
  obtain ⟨edge,hEdge,he⟩ := rspPreparedSweepNext_polytime hS hSetup
  obtain ⟨terminal,hTerminal,ht⟩ := rspPreparedTerminalRecord_polytime hS hSetup
  obtain ⟨f,hf,hf'⟩ := rspMBQCStageDispatch_polytime hSource hEdge hTerminal
  refine ⟨f,hf,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds p plans
  dsimp only
  unfold RSPMBQCFrontNextSpec
  intro m copies terminalFirst view past log keys hValid
  let msg := f (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans)
  have hDispatch := hf' V x tape keyTape maskTape tr sourceRounds terminalFirst m plans
  have hMsg : msg = if tr.length < sourceRounds then source view else if tr.length < terminalFirst then
    edge (rspPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape view plans) else
    (terminal (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans)).take 2 := hDispatch
  constructor
  · intro hEarly hSetupEq
    change msg = _
    rw [hMsg,if_pos hEarly]
    exact hs V p x tape tr hSetupEq hValid
  · intro hSetupEq hKept hSetupModes hPlan
    constructor
    · intro hFirst hNext sizes
      have hSizes : sizes.sum = mbqcPlanEdgeRounds plans := by
        dsimp only [sizes,copies,mbqcPlanEdgeRounds]
        rw [mbqcVerifierCopies_orderedRounds]
      have hWithin : tr.length-sourceRounds < sizes.sum := by
        change tr.length < sourceRounds+mbqcPlanEdgeRounds plans at hNext
        omega
      obtain ⟨j,hIndex,hRound⟩ := mbqcCopyAtRound_within hWithin
      let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
      let eIndex := (mbqcCopyAtRound sizes (tr.length-sourceRounds)).2
      let es := brickworkEdges copies[i].layout.rows copies[i].layout.columns
      have hFit : eIndex < es.length := by
        change (mbqcCopyAtRound sizes (tr.length-sourceRounds)).2 < (copies.map MBQCVerifierCopy.rounds)[j.val]'j.isLt at hRound
        rw [List.getElem_map] at hRound
        exact hRound
      let e := es[eIndex]
      have hAt : es[eIndex]? = some e := List.getElem?_eq_getElem hFit
      refine ⟨i,e,hIndex,hAt,?_⟩
      change msg = _
      rw [hMsg,if_neg (Nat.not_lt.mpr hFirst),if_pos hNext]
      exact he V x tape keyTape maskTape tr sourceRounds p plans i e hSetupEq hValid hKept hSetupModes hPlan hFirst hIndex hAt
    · intro hFirst hNext
      have hBefore : sourceRounds ≤ tr.length := by change sourceRounds+mbqcPlanEdgeRounds plans ≤ tr.length at hFirst; omega
      have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
        rw [mbqcSourceModes_width]
        simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
      have hm : m ≤ p.modes.length := by
        rw [hSetupModes,rspPaddedModes_length,hArea]
        exact (le_max_right p.defect m).trans (rspGridSide_least _).1
      obtain ⟨i,row,hAt,hRec⟩ := ht V x tape keyTape maskTape tr sourceRounds p plans hSetupEq hValid hm hKept hFirst hNext
      let q := copies[i]
      let k := (q.layout.replay q.choice keys maskTape V x tr).outputKey q.layout.columns row
      let command := List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2)))
      have hRecord : terminal (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans) =
          command ++ [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := hRec
      refine ⟨i,row,hAt,?_⟩
      change msg = command
      rw [hMsg,if_neg (Nat.not_lt.mpr hBefore),if_neg (Nat.not_lt.mpr hFirst),hRecord]
      have hLen : command.length = 2 := List.length_ofFn
      rw [List.take_append_of_le_length hLen.ge,List.take_of_length_le hLen.le]

end QSampVerif.HNTest
