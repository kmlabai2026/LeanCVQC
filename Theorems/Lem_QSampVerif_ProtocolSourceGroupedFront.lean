import Theorems.Lem_QSampVerif_ProtocolGroupedSourceCCZBank
import Theorems.Lem_QSampVerif_RSPNativePairedPrefixReplay
import Theorems.Lem_QSampVerif_RSPAcceptedTerminalBank

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 4000000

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

/-- The original preparation tape starts after every fixed source round's coins. -/
theorem ProtocolPreparationFrontSpec.sourceCoins_le_preparationOffset {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {front : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    rspAttemptCount p.calibration p.modes.length p.defect * rspAttemptCoinWidth S p.security p.depth p.bits ≤
      (offset x).length := by
  intro x plans p
  have hOffset : offset x = unary (rspFrontPreparationOffset S p plans) := (hFront lam C tape).2.2.2.2.1
  have hLen : (offset x).length = rspFrontPreparationOffset S p plans := by rw [hOffset]; simp [unary]
  rw [hLen]
  unfold rspFrontPreparationOffset
  omega

/-- The literal front depends on the original Bell verdict and
retained computation labels once the Bell reply has been received. -/
theorem ProtocolPreparationFrontSpec.paired_computation_replay_checks_of_graphCoins {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {front : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right tail : Transcript) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let raw (tr : Transcript) := tr.map fun row => row.2.take (front.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    left.length = 2*N → right.length = 2*N →
    ProtocolGraphCoinsEq lam C boundary sourceBits leftTape rightTape →
    (tail = [] → log leftTape left = log rightTape right) →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ side : NeZero p.side, tail ≠ [] →
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw ((left++tail).take (2*N+1))) =
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw ((right++tail).take (2*N+1)))) →
    (p.modes.length ≤ (log leftTape left).retained.length → (left++tail).length < front.rounds x →
      front.next (front.view x leftTape (left++tail)) = front.next (front.view x rightTape (right++tail))) ∧
    (front.rounds x ≤ (left++tail).length →
      (front.output (front.view x leftTape ((left++tail).take (front.rounds x))) =
      front.output (front.view x rightTape ((right++tail).take (front.rounds x)))) ∧
      ((front.output (front.view x leftTape ((left++tail).take (front.rounds x)))).isSome = true →
        rspAttemptChecks p.calibration p.defect p.modes.length (log leftTape left) = true)) := by
  intro x boundary plans p N sourceBits raw log hLeft hRight hCoins hEmpty hLabels hPairedAccept
  let start := 2*N+1
  let m := mbqcPlanVertices plans
  let keyTape := mbqcKeyTape leftTape sourceBits m
  let maskTape := mbqcMaskTape leftTape sourceBits m
  let L := left++tail
  let R := right++tail
  have hLengths : L.length = R.length := by simp [L,R,hLeft,hRight]
  have hPlan : protocolRosterPlansFromTape lam C boundary rightTape = plans := hCoins.plans.symm
  have hKeys : mbqcKeyTape rightTape sourceBits m = keyTape := hCoins.keys.symm
  have hMasks : mbqcMaskTape rightTape sourceBits m = maskTape := hCoins.masks.symm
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
    by_cases hTail : tail = []
    · exact RSPMBQCFrontNextSpec.message_eq_of_pairedPrefix (left := left) (right := right) (tail := tail)
        hValid hModes hPlans hLeftSetup hRightSetup hLeft hRight hKeep (hEmpty hTail)
        (by rw [← hClock]; exact hBefore) hNextL hNextR
    · exact RSPMBQCFrontNextSpec.message_eq_of_pairedComputationPrefix (left := left) (right := right) (tail := tail)
        hValid hModes hPlans hLeftSetup hRightSetup hLeft hRight hKeep hTail hLabels
        (by rw [← hClock]; exact hBefore) hNextL hNextR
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
    have hTail : tail ≠ [] := by
      intro h
      have h' := hFull
      simp only [h,List.append_nil,hLeft] at h'
      dsimp only [start] at hSource
      omega
    have hSrcRawL : raw (cutL.take start) = raw (L.take start) := by
      rw [show cutL.take start = L.take start by simp [cutL,List.take_take,Nat.min_eq_left hSource]]
    have hSrcRawR : raw (cutR.take start) = raw (R.take start) := by
      rw [show cutR.take start = R.take start by simp [cutR,List.take_take,Nat.min_eq_left hSource]]
    have hPass := hPairedAccept side hTail
    have hLogL : log leftTape (L.take start) = log leftTape left :=
      rspVerifierPrefixLog_appended_tail S p.security p.depth p.bits p.calibration p.defect (front.msgBound x) N
        p.modes (sourceFirstDecoder p.evalCode) leftTape left tail hLeft
    have hLogR : log rightTape (R.take start) = log rightTape right :=
      rspVerifierPrefixLog_appended_tail S p.security p.depth p.bits p.calibration p.defect (front.msgBound x) N
        p.modes (sourceFirstDecoder p.evalCode) rightTape right tail hRight
    let keys := rspMBQCKeyList (log leftTape left) m keyTape
    have hSuffix (j : ℕ) (hj : start ≤ j) :
        ((cutL.getD j ([],[])).2.take (front.msgBound x)).getD 0 false =
        ((cutR.getD j ([],[])).2.take (front.msgBound x)).getD 0 false := by
      have hJL : left.length ≤ j := by dsimp only [start] at hj; omega
      have hJR : right.length ≤ j := by omega
      by_cases h : j < cut
      · simp only [cutL,cutR,L,R,List.getD_eq_getElem?_getD,List.getElem?_take,h,if_true,
          List.getElem?_append_right hJL,List.getElem?_append_right hJR,hLeft,hRight]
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
    have hAccept : accept leftTape cutL = accept rightTape cutR := by
      unfold accept
      rw [hSrcRawL,hSrcRawR]
      exact hPass
    have hRawLogL : log leftTape (cutL.take start) = log leftTape left := by
      unfold log at hLogL ⊢
      rw [hSrcRawL]
      exact hLogL
    have hRawLogR : log rightTape (cutR.take start) = log rightTape right := by
      unfold log at hLogR ⊢
      rw [hSrcRawR]
      exact hLogR
    have hEqualChecks : checks cutL keys maskTape = checks cutR keys maskTape := hChecks
    constructor
    · change front.output (front.view x leftTape cutL) = front.output (front.view x rightTape cutR)
      have hKeyList : rspMBQCKeyList (log leftTape left) m keyTape = rspMBQCKeyList (log rightTape right) m keyTape :=
        rspMBQCKeyList_eq_of_computationLabels (log leftTape left) (log rightTape right) m keyTape hLabels
      rw [hOutL,hOutR,hAccept,hRawLogL,hRawLogR,hKeys,hMasks,← hKeyList,hEqualChecks]
    · intro hLive
      change (front.output (front.view x leftTape cutL)).isSome = true at hLive
      have hPassL : accept leftTape cutL = true := by
        cases he : accept leftTape cutL
        · rw [hOutL,he] at hLive
          simp only [Bool.false_and,Bool.false_eq_true,if_false,Option.isSome_none] at hLive
        · rfl
      have hBeforeTag : (raw (cutL.take start)).take (2*N) = raw left := by
        rw [hSrcRawL]
        change ((L.take start).map (fun row => row.2.take (front.msgBound x))).take (2*N) = _
        rw [← List.map_take,List.take_take,show min (2*N) start = 2*N by dsimp only [start]; omega]
        rw [← hLeft]
        exact congrArg raw List.take_left
      unfold accept rspVerifierAccepted at hPassL
      simp only [Bool.and_eq_true] at hPassL
      have hCounter : rspAttemptChecks p.calibration p.defect p.modes.length
          (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
            (sourceFirstDecoder p.evalCode) leftTape ((raw (cutL.take start)).take (2*N))) = true := hPassL.1.2
      rw [hBeforeTag] at hCounter
      exact hCounter

/-- The literal front depends on the original Bell verdict and
retained computation labels once the Bell reply has been received. -/
theorem ProtocolPreparationFrontSpec.paired_computation_replay_checks {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {front : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right tail : Transcript) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let raw (tr : Transcript) := tr.map fun row => row.2.take (front.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    left.length = 2*N → right.length = 2*N → sourceBits ≤ boundary →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    (tail = [] → log leftTape left = log rightTape right) →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ side : NeZero p.side, tail ≠ [] →
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw ((left++tail).take (2*N+1))) =
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw ((right++tail).take (2*N+1)))) →
    (p.modes.length ≤ (log leftTape left).retained.length → (left++tail).length < front.rounds x →
      front.next (front.view x leftTape (left++tail)) = front.next (front.view x rightTape (right++tail))) ∧
    (front.rounds x ≤ (left++tail).length →
      (front.output (front.view x leftTape ((left++tail).take (front.rounds x))) =
      front.output (front.view x rightTape ((right++tail).take (front.rounds x)))) ∧
      ((front.output (front.view x leftTape ((left++tail).take (front.rounds x)))).isSome = true →
        rspAttemptChecks p.calibration p.defect p.modes.length (log leftTape left) = true)) := by
  intro x boundary plans p N sourceBits raw log hLeft hRight hBoundary hTape
  exact hFront.paired_computation_replay_checks_of_graphCoins lam C leftTape rightTape left right tail hLeft hRight
    (ProtocolGraphCoinsEq.of_drop lam C boundary sourceBits leftTape rightTape hBoundary hTape)

/-- The actual preparation verifier factors through the completed source
log and later private tape. On the full retained bank, paired prefixes
send the same tag and preparation commands. Their completed preparation
verdicts agree even when the original source aborts. -/
theorem ProtocolPreparationFrontSpec.paired_source_replay_checks {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {front : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right tail : Transcript) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let raw (tr : Transcript) := tr.map fun row => row.2.take (front.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    left.length = 2*N → right.length = 2*N → sourceBits ≤ boundary →
    leftTape.drop sourceBits = rightTape.drop sourceBits → log leftTape left = log rightTape right →
    (p.modes.length ≤ (log leftTape left).retained.length → (left++tail).length < front.rounds x →
      front.next (front.view x leftTape (left++tail)) = front.next (front.view x rightTape (right++tail))) ∧
    (front.rounds x ≤ (left++tail).length →
      (front.output (front.view x leftTape ((left++tail).take (front.rounds x))) =
      front.output (front.view x rightTape ((right++tail).take (front.rounds x)))) ∧
      ((front.output (front.view x leftTape ((left++tail).take (front.rounds x)))).isSome = true →
        rspAttemptChecks p.calibration p.defect p.modes.length (log leftTape left) = true)) := by
  intro x boundary plans p N sourceBits raw log hLeft hRight hBoundary hTape hLog
  apply hFront.paired_computation_replay_checks lam C leftTape rightTape left right tail hLeft hRight hBoundary hTape
    (fun _ => hLog) (congrArg RSPAttemptLog.computationLabels hLog)
  intro side hTail
  exact @rspVerifierAccepted_eq_of_pairedPrefix S p.security p.depth p.bits p.calibration p.defect p.side (front.msgBound x) side
    p.modes (sourceFirstDecoder p.evalCode) leftTape rightTape left right tail hLeft hRight hTail hLog

/-- The original continuation replay, with the retained-count form of
the accepted source guard for the existing front consumers. -/
theorem ProtocolPreparationFrontSpec.paired_source_replay {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {front : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right tail : Transcript) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let raw (tr : Transcript) := tr.map fun row => row.2.take (front.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    left.length = 2*N → right.length = 2*N → sourceBits ≤ boundary →
    leftTape.drop sourceBits = rightTape.drop sourceBits → log leftTape left = log rightTape right →
    (p.modes.length ≤ (log leftTape left).retained.length → (left++tail).length < front.rounds x →
      front.next (front.view x leftTape (left++tail)) = front.next (front.view x rightTape (right++tail))) ∧
    (front.rounds x ≤ (left++tail).length →
      (front.output (front.view x leftTape ((left++tail).take (front.rounds x))) =
      front.output (front.view x rightTape ((right++tail).take (front.rounds x)))) ∧
      ((front.output (front.view x leftTape ((left++tail).take (front.rounds x)))).isSome = true →
        p.modes.length ≤ (log leftTape left).retained.length)) := by
  intro x boundary plans p N sourceBits raw log hLeft hRight hBoundary hTape hLog
  obtain ⟨hNext,hOut⟩ := hFront.paired_source_replay_checks lam C leftTape rightTape left right tail
    hLeft hRight hBoundary hTape hLog
  refine ⟨hNext,fun hAfter => ⟨(hOut hAfter).1,fun hAccept => ?_⟩⟩
  have h := (hOut hAfter).2 hAccept
  simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

end QSampVerif.HNTest.NativeMeasurement
