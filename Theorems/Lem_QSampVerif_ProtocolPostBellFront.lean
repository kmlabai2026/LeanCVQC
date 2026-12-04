import Theorems.Lem_QSampVerif_ProtocolSourceGroupedFront
import Theorems.Lem_QSampVerif_NativeReportOnlyTail

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ MBQCPadWord
attribute [local irreducible] protocolScale

private def FrontReplayAt (S : QFHEScheme) (setup : Str → Str) (front : ClassicalVerifier)
    (x tape : Str) (plans : List MBQCCopyPlan) (p : RSPPublicSetup) : Prop :=
  ∀ (_side : NeZero p.side),
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let m := mbqcPlanVertices plans
    let keyTape := mbqcKeyTape tape sourceBits m
    let maskTape := mbqcMaskTape tape sourceBits m
    ∀ tr : Transcript,
      setup (front.view x tape tr) = p.encode ∧
      RSPMBQCFrontNextSpec S setup front x tape keyTape maskTape tr start p plans
        (front.next (front.view x tape tr)) ∧
      (start+mbqcPlanEdgeRounds plans ≤ tr.length →
        let raw := (tr.take start).map fun row => row.2.take p.messageCap
        let srcAccept := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let keys := rspMBQCKeyList log m keyTape
        let checks := (mbqcVerifierCopies 0 0 start plans).map
          (fun q => (q.layout.replay q.choice keys maskTape front x tr).accepts q.layout.columns)
        front.output (front.view x tape tr) = if srcAccept && checks.all id then some [] else none)

/-- Once the original tag round has passed, the preparation commands and
verdict depend on the retained axes and outcomes, subsequent replies, and
the later private tape. This permits an independent source transcript to
supply the same labels while preserving the actual tag decision. -/
theorem ProtocolPreparationFrontSpec.paired_postBell_replay_computationLabels {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {front : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right tail : Transcript)
    (omitOutgoing : Bool := false) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let raw (tr : Transcript) := tr.map fun row => row.2.take (front.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    left.length = start → right.length = start → sourceBits ≤ boundary →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ (_ : NeZero p.side),
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw left) = true ∧
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw right) = true) →
    (p.modes.length ≤ (log leftTape left).retained.length → (left++tail).length < front.rounds x →
      front.next (front.view x leftTape (left++tail)) = front.next (front.view x rightTape (right++replayTail omitOutgoing tail))) ∧
    (front.rounds x ≤ (left++tail).length →
      (front.output (front.view x leftTape ((left++tail).take (front.rounds x))) =
      front.output (front.view x rightTape ((right++replayTail omitOutgoing tail).take (front.rounds x)))) ∧
      ((front.output (front.view x leftTape ((left++tail).take (front.rounds x)))).isSome = true →
        p.modes.length ≤ (log leftTape left).retained.length)) := by
  intro x boundary plans p N sourceBits start raw log hLeft hRight hBoundary hTape hLog hAccept
  have hRead (pre tail : Transcript) (hPre : pre.length = start) : (pre++tail).take start = pre := by
    rw [← hPre,List.take_append_length]
  let m := mbqcPlanVertices plans
  let keyTape := mbqcKeyTape leftTape sourceBits m
  let maskTape := mbqcMaskTape leftTape sourceBits m
  let L := left++tail
  let R := right++replayTail omitOutgoing tail
  have hLengths : L.length = R.length := by simp only [L,R,List.length_append,hLeft,hRight,replayTail_length]
  have hPlan : protocolRosterPlansFromTape lam C boundary rightTape = plans :=
    (protocolRosterPlansFromTape_eq_of_drop lam C sourceBits boundary leftTape rightTape hBoundary hTape).symm
  have hCoin (j : ℕ) (hj : sourceBits ≤ j) : leftTape.getD j false = rightTape.getD j false := by
    have h := congrArg (fun tape : Str => tape[j-sourceBits]?) hTape
    have he : sourceBits+(j-sourceBits)=j := by omega
    simp only [List.getElem?_drop] at h
    rw [he] at h
    simp only [List.getD_eq_getElem?_getD,h]
  have hKeys : mbqcKeyTape rightTape sourceBits m = keyTape := by
    apply congrArg List.ofFn
    funext j
    exact (hCoin _ (by omega)).symm
  have hMasks : mbqcMaskTape rightTape sourceBits m = maskTape := by
    apply congrArg List.ofFn
    funext j
    exact (hCoin _ (by omega)).symm
  have hF := hFront lam C leftTape
  have hReplay (tape : Str) :
      FrontReplayAt S setup front x tape (protocolRosterPlansFromTape lam C boundary tape)
        (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
          (protocolRosterPlansFromTape lam C boundary tape)) := by
    intro side
    exact (hFront lam C tape).2.2.2.2.2.2.2.2.2
  have hReplayL : FrontReplayAt S setup front x leftTape plans p := hReplay leftTape
  have hReplayR := hReplay rightTape
  rw [hPlan] at hReplayR
  have hReplayR : FrontReplayAt S setup front x rightTape plans p := hReplayR
  have hValid : p.Valid := hF.2.2.2.1
  have hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) := rfl
  have hPlans : ∀ q ∈ plans, q.Valid := protocolRosterPlansFromTape_valid lam C boundary leftTape
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C boundary leftTape
  have hClock : front.rounds x = start+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds).sum := by
    rw [mbqcVerifierCopies_terminalRounds,hGeo]
    exact hF.2.2.2.2.2.2.1
  have hCap : front.msgBound x = p.messageCap := hF.2.2.2.2.2.2.2.2.1
  let side : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  have hReplayL := hReplayL side
  have hReplayR := hReplayR side
  have hRawAt (i : ℕ) (hi : start ≤ i) :
      (((L.getD i ([],[])).2.take (front.msgBound x)).getD 0 false) =
      (((R.getD i ([],[])).2.take (front.msgBound x)).getD 0 false) := by
    have hl : left.length ≤ i := hLeft.symm ▸ hi
    have hr : right.length ≤ i := hRight.symm ▸ hi
    rw [show (L.getD i ([],[])).2 = (tail.getD (i-start) ([],[])).2 by
      simp only [L,List.getD_eq_getElem?_getD,List.getElem?_append_right hl,hLeft],
      show (R.getD i ([],[])).2 = ((replayTail omitOutgoing tail).getD (i-start) ([],[])).2 by
      simp only [R,List.getD_eq_getElem?_getD,List.getElem?_append_right hr,hRight],replayTail_snd_getD]
  constructor
  · intro hKeep hBefore
    have hLeftSetup (tr : Transcript) : setup (front.view x leftTape tr) = p.encode := hReplayL tr |>.1
    have hRightSetup (tr : Transcript) : setup (front.view x rightTape tr) = p.encode := hReplayR tr |>.1
    have hNextL : RSPMBQCFrontNextSpec S setup front x leftTape keyTape maskTape L start p plans
        (front.next (front.view x leftTape L)) := hReplayL L |>.2.1
    have hNextR : RSPMBQCFrontNextSpec S setup front x rightTape keyTape maskTape R start p plans
        (front.next (front.view x rightTape R)) := by
      rw [← hKeys,← hMasks]
      exact hReplayR R |>.2.1
    have hPast : start ≤ L.length := by simp only [L,List.length_append,hLeft]; omega
    have hLength : L.length = R.length := hLengths
    apply RSPMBQCFrontNextSpec.message_eq_of_computationLabels hNextL hNextR hValid (hLeftSetup _) (hRightSetup _)
      hModes hPlans hLength hPast (by rw [← hClock]; exact hBefore) hRawAt
    · change p.modes.length ≤ (log leftTape (L.take start)).retained.length
      exact (congrArg (fun t => p.modes.length ≤ (log leftTape t).retained.length) (hRead left tail hLeft)).mpr hKeep
    · change (log leftTape (L.take start)).computationLabels = (log rightTape (R.take start)).computationLabels
      exact (congrArg (fun t => (log leftTape t).computationLabels) (hRead left tail hLeft)).trans
        (hLog.trans (congrArg (fun t => (log rightTape t).computationLabels) (hRead right (replayTail omitOutgoing tail) hRight)).symm)
  · intro hFull
    let cut := front.rounds x
    let cutL := L.take cut
    let cutR := R.take cut
    have hSource : start ≤ cut := by
      change start ≤ front.rounds x
      rw [hClock]
      omega
    have hPreps : start+mbqcPlanEdgeRounds plans ≤ cut := by
      change _ ≤ front.rounds x
      rw [hClock]
      omega
    have hFullL : cut ≤ L.length := hFull
    have hFullR : cut ≤ R.length := hFullL.trans_eq hLengths
    have hCutL : cutL.length = cut := by rw [show cutL = L.take cut from rfl,List.length_take,Nat.min_eq_left hFullL]
    have hCutR : cutR.length = cut := by rw [show cutR = R.take cut from rfl,List.length_take,Nat.min_eq_left hFullR]
    have hSrcL : cutL.take start = left := by
      change (L.take cut).take start = left
      rw [List.take_take,Nat.min_eq_left hSource,hRead left tail hLeft]
    have hSrcR : cutR.take start = right := by
      change (R.take cut).take start = right
      rw [List.take_take,Nat.min_eq_left hSource,hRead right (replayTail omitOutgoing tail) hRight]
    let keys := rspMBQCKeyList (log leftTape left) m keyTape
    have hSuffix (j : ℕ) (hj : start ≤ j) :
        ((cutL.getD j ([],[])).2.take (front.msgBound x)).getD 0 false =
        ((cutR.getD j ([],[])).2.take (front.msgBound x)).getD 0 false := by
      by_cases h : j < cut
      · have hA : (cutL.getD j ([],[])).2 = (L.getD j ([],[])).2 := by
          simp only [cutL,List.getD_eq_getElem?_getD,List.getElem?_take,h,if_true]
        have hB : (cutR.getD j ([],[])).2 = (R.getD j ([],[])).2 := by
          simp only [cutR,List.getD_eq_getElem?_getD,List.getElem?_take,h,if_true]
        rw [hA,hB]
        exact hRawAt j hj
      · simp [cutL,cutR,List.getD_eq_getElem?_getD,h]
    have hChecks := mbqcPreparationChecks_eq_of_sourceLog start plans keys maskTape front x cutL cutR hSuffix
    have hFinishL : start+mbqcPlanEdgeRounds plans ≤ cutL.length := hPreps.trans_eq hCutL.symm
    have hFinishR : start+mbqcPlanEdgeRounds plans ≤ cutR.length := hPreps.trans_eq hCutR.symm
    have hOutputL := (hReplayL cutL).2.2 hFinishL
    have hOutputR := (hReplayR cutR).2.2 hFinishR
    rw [← hCap] at hOutputL hOutputR
    let accept (tape : Str) (tr : Transcript) := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect
      p.side p.modes (sourceFirstDecoder p.evalCode) tape (raw (tr.take start))
    let checks (tr : Transcript) (ks : List Key) (masks : Str) :=
      ((mbqcVerifierCopies 0 0 start plans).map fun q => (q.layout.replay q.choice ks masks front x tr).accepts q.layout.columns).all id
    have hOutL : front.output (front.view x leftTape cutL) =
        (if accept leftTape cutL && checks cutL (rspMBQCKeyList (log leftTape (cutL.take start)) m keyTape) maskTape
          then some [] else none) := hOutputL
    have hOutR : front.output (front.view x rightTape cutR) =
        (if accept rightTape cutR && checks cutR (rspMBQCKeyList (log rightTape (cutR.take start)) m
          (mbqcKeyTape rightTape sourceBits m)) (mbqcMaskTape rightTape sourceBits m) then some [] else none) := hOutputR
    have hAcceptL : accept leftTape cutL = true := by
      unfold accept
      exact (congrArg (fun tr => rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw tr)) hSrcL).trans (hAccept side).1
    have hAcceptR : accept rightTape cutR = true := by
      unfold accept
      exact (congrArg (fun tr => rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw tr)) hSrcR).trans (hAccept side).2
    have hKeyList := rspMBQCKeyList_eq_of_computationLabels (log leftTape left) (log rightTape right) m keyTape hLog
    have hEqualChecks : checks cutL keys maskTape = checks cutR keys maskTape := hChecks
    constructor
    · change front.output (front.view x leftTape cutL) = front.output (front.view x rightTape cutR)
      rw [hOutL,hOutR,hAcceptL,hAcceptR,hSrcL,hSrcR,hKeys,hMasks,← hKeyList,hEqualChecks]
    · intro _
      have hAccepted := rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side
        p.modes (sourceFirstDecoder p.evalCode) leftTape (raw left) (hAccept side).1
      exact hAccepted.ge

/-- Original post-Bell replay for equal complete retained private labels. -/
theorem ProtocolPreparationFrontSpec.paired_postBell_replay {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {front : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right tail : Transcript)
    (omitOutgoing : Bool := false) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let raw (tr : Transcript) := tr.map fun row => row.2.take (front.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    left.length = start → right.length = start → sourceBits ≤ boundary →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).retainedLabels = (log rightTape right).retainedLabels →
    (∀ (_ : NeZero p.side),
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw left) = true ∧
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw right) = true) →
    (p.modes.length ≤ (log leftTape left).retained.length → (left++tail).length < front.rounds x →
      front.next (front.view x leftTape (left++tail)) = front.next (front.view x rightTape (right++replayTail omitOutgoing tail))) ∧
    (front.rounds x ≤ (left++tail).length →
      (front.output (front.view x leftTape ((left++tail).take (front.rounds x))) =
      front.output (front.view x rightTape ((right++replayTail omitOutgoing tail).take (front.rounds x)))) ∧
      ((front.output (front.view x leftTape ((left++tail).take (front.rounds x)))).isSome = true →
        p.modes.length ≤ (log leftTape left).retained.length)) := by
  intro x boundary plans p N sourceBits start raw log hLeft hRight hBoundary hTape hLog hAccept
  exact hFront.paired_postBell_replay_computationLabels lam C leftTape rightTape left right tail omitOutgoing
    hLeft hRight hBoundary hTape
    (rspComputationLabels_eq_of_retainedLabels (log leftTape left) (log rightTape right) hLog) hAccept

end QSampVerif.HNTest.NativeMeasurement
