import Theorems.Lem_QSampVerif_RSPNativeWindowFrontReplay
import Theorems.Lem_QSampVerif_RSPAcceptedPrefixKeys

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 750000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval

private def rawReplies (cap : ℕ) (tr : Transcript) : List Str :=
  tr.map fun row => row.2.take cap

/-- Appended non-source records, including the single terminal tag reply,
do not change the completed source attempt log read by the verifier. -/
theorem rspVerifierPrefixLog_appended_tail (S : QFHEScheme) (κ L bits C₀ d cap n : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (past tail : Transcript) (hPrefix : past.length = 2*n) :
    rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (rawReplies cap ((past ++ tail).take (2*n+1))) =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (rawReplies cap past) := by
  let raw := rawReplies cap ((past ++ tail).take (2*n+1))
  have hLen : raw.length ≤ 2*n+1 := by simp [raw,rawReplies]
  rw [← rspVerifierPrefixLog_takeBeforeTag S κ L bits C₀ d modes decode tape raw n hLen]
  dsimp only [raw,rawReplies]
  rw [← List.map_take,List.take_take,show min (2*n) (2*n+1) = 2*n by omega,← hPrefix,List.take_left]

private theorem rawReport_suffix_same (cap : ℕ) (left right tail : Transcript)
    (hPrefix : left.length = right.length) (j : ℕ) (hAfter : left.length ≤ j) :
    (((left ++ tail).getD j ([],[])).2.take cap).getD 0 false =
      (((right ++ tail).getD j ([],[])).2.take cap).getD 0 false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right hAfter,
    List.getElem?_append_right (hPrefix ▸ hAfter),hPrefix]

/-- At the first post-attempt position the actual tag request is
determined by the recorded verdicts and retained source labels. -/
theorem rspVerifierNext_eq_of_prefixLog (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (leftTape rightTape : Str)
    (left right : List Str) (hLeft : left.length = 2*rspAttemptCount C₀ modes.length d)
    (hRight : right.length = left.length)
    (hLog : rspVerifierPrefixLog S κ L bits C₀ d modes decode leftTape left =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode rightTape right) :
    rspVerifierNext S κ L bits C₀ d r modes decode leftTape left =
      rspVerifierNext S κ L bits C₀ d r modes decode rightTape right := by
  have hL := rspVerifierPrefixLog_count S κ L bits C₀ d modes decode leftTape left
  have hCount : (rspVerifierPrefixLog S κ L bits C₀ d modes decode leftTape left).attempts =
      rspAttemptCount C₀ modes.length d := hL.trans (by omega)
  simp only [rspVerifierNext,← hLog,hCount,lt_self_iff_false,if_false,hRight,hLeft,true_and]

/-- Once the Bell reply is recorded, the original preparation
commands depend on the retained computation labels and shared later
reports. -/
theorem RSPMBQCFrontNextSpec.message_eq_of_pairedComputationPrefix {S : QFHEScheme} {setup : Str → Str}
    {V : ClassicalVerifier} {x leftTape rightTape keyTape maskTape : Str}
    {left right tail : Transcript} {p : RSPPublicSetup}
    {plans : List MBQCCopyPlan} {leftMsg rightMsg : Str}
    (hValid : p.Valid) (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hLeftSetup : ∀ tr, setup (V.view x leftTape tr) = p.encode)
    (hRightSetup : ∀ tr, setup (V.view x rightTape tr) = p.encode) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape (rawReplies (V.msgBound x) tr)
    left.length = 2*N → right.length = 2*N →
    p.modes.length ≤ (log leftTape left).retained.length →
    tail ≠ [] → (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (left ++ tail).length < start+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds).sum →
    RSPMBQCFrontNextSpec S setup V x leftTape keyTape maskTape (left ++ tail) start p plans leftMsg →
    RSPMBQCFrontNextSpec S setup V x rightTape keyTape maskTape (right ++ tail) start p plans rightMsg →
    leftMsg = rightMsg := by
  intro N start log hLeft hRight hKeep hNonempty hLog hDone hL hR
  have hTail : 0 < tail.length := List.length_pos_iff.mpr hNonempty
  have hFinish : start ≤ (left ++ tail).length := by
    dsimp only [start]
    rw [List.length_append,hLeft]
    omega
  have hLengths : (left ++ tail).length = (right ++ tail).length := by
    simp only [List.length_append,hLeft,hRight]
  apply RSPMBQCFrontNextSpec.message_eq_of_computationLabels hL hR hValid
    (hLeftSetup _) (hRightSetup _) hModes hPlans hLengths hFinish hDone
  · intro j hj
    exact rawReport_suffix_same (V.msgBound x) left right tail (hLeft.trans hRight.symm) j (by omega)
  · change p.modes.length ≤ (log leftTape ((left ++ tail).take start)).retained.length
    have hLogLeft : log leftTape ((left ++ tail).take start) = log leftTape left :=
      rspVerifierPrefixLog_appended_tail S p.security p.depth p.bits p.calibration p.defect (V.msgBound x) N
        p.modes (sourceFirstDecoder p.evalCode) leftTape left tail hLeft
    rwa [hLogLeft]
  · change (log leftTape ((left ++ tail).take start)).computationLabels =
      (log rightTape ((right ++ tail).take start)).computationLabels
    have hLogLeft : log leftTape ((left ++ tail).take start) = log leftTape left :=
      rspVerifierPrefixLog_appended_tail S p.security p.depth p.bits p.calibration p.defect (V.msgBound x) N
        p.modes (sourceFirstDecoder p.evalCode) leftTape left tail hLeft
    have hLogRight : log rightTape ((right ++ tail).take start) = log rightTape right :=
      rspVerifierPrefixLog_appended_tail S p.security p.depth p.bits p.calibration p.defect (V.msgBound x) N
        p.modes (sourceFirstDecoder p.evalCode) rightTape right tail hRight
    rwa [hLogLeft,hLogRight]

/-- The literal shared tail sends the same tag, edge, and terminal
messages whenever the completed source logs agree. -/
theorem RSPMBQCFrontNextSpec.message_eq_of_pairedPrefix {S : QFHEScheme} {setup : Str → Str}
    {V : ClassicalVerifier} {x leftTape rightTape keyTape maskTape : Str}
    {left right tail : Transcript} {p : RSPPublicSetup}
    {plans : List MBQCCopyPlan} {leftMsg rightMsg : Str}
    (hValid : p.Valid) (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hLeftSetup : ∀ tr, setup (V.view x leftTape tr) = p.encode)
    (hRightSetup : ∀ tr, setup (V.view x rightTape tr) = p.encode) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape (rawReplies (V.msgBound x) tr)
    left.length = 2*N → right.length = 2*N →
    p.modes.length ≤ (log leftTape left).retained.length →
    log leftTape left = log rightTape right →
    (left ++ tail).length < start+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds).sum →
    RSPMBQCFrontNextSpec S setup V x leftTape keyTape maskTape (left ++ tail) start p plans leftMsg →
    RSPMBQCFrontNextSpec S setup V x rightTape keyTape maskTape (right ++ tail) start p plans rightMsg →
    leftMsg = rightMsg := by
  intro N start log hLeft hRight hKeep hLog hDone hL hR
  by_cases hempty : tail = []
  · subst tail
    simp only [List.append_nil] at hL hR
    have hLeftMsg := (hL hValid).1 (by omega) (hLeftSetup left)
    have hRightMsg := (hR hValid).1 (by omega) (hRightSetup right)
    rw [hLeftMsg,hRightMsg]
    apply rspVerifierNext_eq_of_prefixLog
    · simp only [List.length_map,hLeft]
      rfl
    · simp only [List.length_map,hLeft,hRight]
    · exact hLog
  · exact RSPMBQCFrontNextSpec.message_eq_of_pairedComputationPrefix hValid hModes hPlans hLeftSetup hRightSetup
      hLeft hRight hKeep hempty (congrArg RSPAttemptLog.computationLabels hLog) hDone hL hR

/-- Two raw prefixes with the same grouped verifier log give the same
source acceptance under the shared literal tag reply. -/
theorem rspVerifierAccepted_eq_of_prefixLog (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (leftTape rightTape tag : Str)
    (left right : List Str) (hLeft : left.length = 2*rspAttemptCount C₀ modes.length d)
    (hRight : right.length = left.length)
    (hLog : rspVerifierPrefixLog S κ L bits C₀ d modes decode leftTape left =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode rightTape right) :
    rspVerifierAccepted S κ L bits C₀ d r modes decode leftTape (left ++ [tag]) =
      rspVerifierAccepted S κ L bits C₀ d r modes decode rightTape (right ++ [tag]) := by
  let n := 2*rspAttemptCount C₀ modes.length d
  have hRead (past : List Str) (h : past.length = n) :
      (past ++ [tag]).take n = past ∧ (past ++ [tag]).getD n [] = tag ∧ (past ++ [tag]).length = n+1 := by
    rw [← h,List.take_append_length,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    simp
  have hL := hRead left hLeft
  have hR := hRead right (hRight.trans hLeft)
  unfold rspVerifierAccepted
  change (decide ((left ++ [tag]).length = n+1) && rspAttemptChecks C₀ d modes.length
    (rspVerifierPrefixLog S κ L bits C₀ d modes decode leftTape ((left ++ [tag]).take n)) &&
    rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode leftTape ((left ++ [tag]).take n))
      ((left ++ [tag]).getD n [])) =
    (decide ((right ++ [tag]).length = n+1) && rspAttemptChecks C₀ d modes.length
      (rspVerifierPrefixLog S κ L bits C₀ d modes decode rightTape ((right ++ [tag]).take n)) &&
      rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode rightTape ((right ++ [tag]).take n))
        ((right ++ [tag]).getD n []))
  simp only [hL.1,hL.2.1,hL.2.2,hR.1,hR.2.1,hR.2.2,hLog,decide_true]

/-- Appending a shared post-source transcript preserves the original
source decision whenever the completed grouped source logs agree. -/
theorem rspVerifierAccepted_eq_of_pairedPrefix (S : QFHEScheme) (κ L bits C₀ d r cap : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (leftTape rightTape : Str)
    (left right tail : Transcript) :
    let N := rspAttemptCount C₀ modes.length d
    let start := 2*N+1
    left.length = 2*N → right.length = 2*N → tail ≠ [] →
    rspVerifierPrefixLog S κ L bits C₀ d modes decode leftTape (rawReplies cap left) =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode rightTape (rawReplies cap right) →
    rspVerifierAccepted S κ L bits C₀ d r modes decode leftTape (rawReplies cap ((left ++ tail).take start)) =
      rspVerifierAccepted S κ L bits C₀ d r modes decode rightTape (rawReplies cap ((right ++ tail).take start)) := by
  intro N start hLeft hRight hTail hLog
  cases tail with
  | nil => exact False.elim (hTail rfl)
  | cons row rest =>
    have hTake (past : Transcript) (hLen : past.length = 2*N) :
        (past ++ row::rest).take start = past ++ [row] := by
      rw [List.take_append,List.take_of_length_le (show past.length ≤ start by omega)]
      rw [show start-past.length = 1 by omega]
      rfl
    rw [hTake left hLeft,hTake right hRight]
    simp only [rawReplies,List.map_append,List.map_cons,List.map_nil]
    exact rspVerifierAccepted_eq_of_prefixLog S κ L bits C₀ d r modes decode leftTape rightTape
      (row.2.take cap) _ _ (by simpa only [List.length_map] using hLeft)
      (by simpa only [List.length_map] using hRight.trans hLeft.symm) hLog

end QSampVerif.HNTest
