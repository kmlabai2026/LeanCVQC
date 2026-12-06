import Theorems.Lem_QSampVerif_NativeSourceLowPathResampling

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 11300

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- Changing retained first requests and fresh retained answers keeps
the score and public Bell question if the original keep schedule,
test requests and test openings agree. -/
theorem withFreshLabels_score_bellQuestion_of_requests
    {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family) (C₀ d K N r : ℕ)
    (hClock : windows.flatten = List.range N)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) K N)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
    (hReq : sourceRequestPrepares p.request = sourceRequestPrepares request)
    (hTest : ∀ j, sourceRequestPrepares p.request j = false → p.request j = request j) :
    let q := p.withFreshLabels request fresh
    rspAttemptChecks C₀ d K (q.log K) = rspAttemptChecks C₀ d K (p.log K) ∧
      rspVerifierTagMessage r (q.log K) = rspVerifierTagMessage r (p.log K) := by
  intro q
  have hQReq : sourceRequestPrepares q.request = sourceRequestPrepares p.request := hReq.symm
  have hPrep (i : Fin windows.before.length) : sourceRequestPrepares p.request (windows.before.get i).2 = true := by
    have hMem : (windows.before.get i).2 ∈ rspKeptIndices (sourceRequestPrepares p.request) K N := by
      rw [← hKeep]
      exact List.mem_map.mpr ⟨windows.before.get i,List.get_mem _ _,rfl⟩
    exact (List.mem_filter.mp (List.mem_of_mem_take hMem)).2
  have hPrepQ (i : Fin windows.before.length) : sourceRequestPrepares q.request (windows.before.get i).2 = true := by
    rw [hQReq]
    exact hPrep i
  obtain ⟨rowsL,hClockL,hRecordsL,hValidL,hOpenL⟩ := q.openedRows hPrepQ
  obtain ⟨rowsR,hClockR,hRecordsR,hValidR,hOpenR⟩ := p.openedRows hPrep
  have hOpen : rowsL.map NativeSourceOpenedRow.opening = rowsR.map NativeSourceOpenedRow.opening :=
    hOpenL.trans ((p.withFreshLabels_openings request fresh).trans hOpenR.symm)
  have hCounts := nativeSourceOpenedRows_sameCounts K N p.decode q.request p.request rowsL rowsR
    (hClockL.trans hClock) (hClockR.trans hClock) hOpen hValidL hValidR
    hQReq (fun i hi => (hTest i ((congrFun hQReq i).symm.trans hi)).symm)
  dsimp only at hCounts
  rw [hRecordsL,hRecordsR] at hCounts
  let leftLog := q.log K
  let rightLog := p.log K
  change (leftLog.attempts,leftLog.tests,leftLog.wins) = (rightLog.attempts,rightLog.tests,rightLog.wins) at hCounts
  have hAttempts (w : NativeSourceLowFixedPath P S κ L windows family)
      (hw : sourceRequestPrepares w.request = sourceRequestPrepares p.request) :
      ((w.log K).retained.reverse.map fun row => unary row.attempt) = (windows.before.map Prod.snd).map unary := by
    have hLen : w.trailing.1.length = N := by rw [w.shape.2,hClock,List.length_range]
    change ((nativeSourceGroupedLog K w.request w.trailing.1).retained.reverse.map fun row => unary row.attempt) = _
    rw [nativeSourceGroupedLog_eq_protected]
    simp only [nativeSourceProtectedLog,List.reverse_reverse,List.map_map,Function.comp_def,hLen,hw,← hKeep]
  have hAddr := (hAttempts q hQReq).trans (hAttempts p rfl).symm
  have hSize : leftLog.retained.length = rightLog.retained.length := by
    simpa only [List.length_map,List.length_reverse] using congrArg List.length hAddr
  have hTests : leftLog.tests = rightLog.tests := congrArg (fun a : ℕ × ℕ × ℕ => a.2.1) hCounts
  have hWins : leftLog.wins = rightLog.wins := congrArg (fun a : ℕ × ℕ × ℕ => a.2.2) hCounts
  constructor
  · change rspAttemptChecks C₀ d K leftLog = rspAttemptChecks C₀ d K rightLog
    rw [rspAttemptChecks,rspAttemptChecks,hSize,hTests,hWins]
  · unfold rspVerifierTagMessage
    rw [hAddr]

/-- In the original source schedule the score and public Bell question
are constant when only fresh retained answers are resampled. -/
theorem withFreshLabels_score_bellQuestion
    {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family) (C₀ d K N r : ℕ)
    (hClock : windows.flatten = List.range N)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) K N)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
    (hReq : p.request = request) :
    let q := p.withFreshLabels request fresh
    rspAttemptChecks C₀ d K (q.log K) = rspAttemptChecks C₀ d K (p.log K) ∧
      rspVerifierTagMessage r (q.log K) = rspVerifierTagMessage r (p.log K) :=
  p.withFreshLabels_score_bellQuestion_of_requests C₀ d K N r hClock hKeep request fresh
    (congrArg sourceRequestPrepares hReq) (fun i _ => congrFun hReq i)

/-- Reticketing the computation ports while preserving the original
retained tag data keeps the exact checked private tag table. -/
theorem withFreshLabels_tagLabels_of_requests
    {P : Prover} {S : QFHEScheme} {κ L r N : ℕ} [NeZero r] {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family) (hLen : windows.before.length = r*r)
    (hClock : windows.flatten = List.range N)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
    (hReq : sourceRequestPrepares p.request = sourceRequestPrepares request)
    (hAxes : ∀ (i : Fin windows.before.length) (j : Fin 8),
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (p.request (windows.before.get i).2) j.succ)
    (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    let q := p.withFreshLabels request fresh
    (∀ (i : Fin windows.before.length) (j : Fin 8),
      nativeSourceLowActiveKeptLabel (family i) (q.raw i).2 j.succ =
        nativeSourceLowActiveKeptLabel (family i) (p.raw i).2 j.succ) →
    rspTagPrivateLabel r ((q.log (r*r)).withCheckedTags r marks a) =
      rspTagPrivateLabel r ((p.log (r*r)).withCheckedTags r marks a) := by
  intro q hTagAnswers
  have hQReq : sourceRequestPrepares q.request = sourceRequestPrepares p.request := hReq.symm
  have hKeepQ : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares q.request) (r*r) N := by
    rw [hQReq]
    exact hKeep
  have hP := ((p.retained_length (r*r) N hClock hKeep).trans hLen).ge
  have hQ := ((q.retained_length (r*r) N hClock hKeepQ).trans hLen).ge
  funext ⟨v,j⟩
  let i := Fin.cast hLen.symm (rspTagVertexOrder r v)
  have hLeft := p.retainedRow hLen hClock hKeep hP v
  have hRight := q.retainedRow hLen hClock hKeepQ hQ v
  have hLabel : rspTagPrivateLabel r (q.log (r*r)) (v,j) = rspTagPrivateLabel r (p.log (r*r)) (v,j) := by
    rw [rspTagPrivateLabel_kept r _ hP,rspTagPrivateLabel_kept r _ hQ,hLeft,hRight]
    change (sourceRequestAxes (q.request (windows.before.get i).2) j.succ,
      nativeSourceLowActiveKeptLabel (family i) (q.raw i).2 j.succ) =
      (sourceRequestAxes (p.request (windows.before.get i).2) j.succ,
        nativeSourceLowActiveKeptLabel (family i) (p.raw i).2 j.succ)
    exact Prod.ext (hAxes i j) (hTagAnswers i j)
  rw [RSPAttemptLog.withCheckedTags_tag r marks (q.log (r*r)) a hQ,
    RSPAttemptLog.withCheckedTags_tag r marks (p.log (r*r)) a hP,hLabel]

/-- The original private Bell check is determined by the retained tag
ports and the original keep schedule. Resampling the computation axes
and first answers preserves every Bell verdict on the same checked tags. -/
theorem withFreshLabels_tagParity_of_requests
    {P : Prover} {S : QFHEScheme} {κ L r N : ℕ} [NeZero r] {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family) (hLen : windows.before.length = r*r)
    (hClock : windows.flatten = List.range N)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
    (hReq : sourceRequestPrepares p.request = sourceRequestPrepares request)
    (hAxes : ∀ (i : Fin windows.before.length) (j : Fin 8),
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (p.request (windows.before.get i).2) j.succ)
    (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (reply : Str) :
    let q := p.withFreshLabels request fresh
    (∀ (i : Fin windows.before.length) (j : Fin 8),
      nativeSourceLowActiveKeptLabel (family i) (q.raw i).2 j.succ =
        nativeSourceLowActiveKeptLabel (family i) (p.raw i).2 j.succ) →
    rspTagReplyAccepted r ((q.log (r*r)).withCheckedTags r marks a) reply =
      rspTagReplyAccepted r ((p.log (r*r)).withCheckedTags r marks a) reply := by
  intro q hTagAnswers
  have hTags := p.withFreshLabels_tagLabels_of_requests hLen hClock hKeep request fresh hReq hAxes marks a hTagAnswers
  unfold rspTagReplyAccepted
  rw [hTags]

/-- Fresh retained answers leave the original private Bell verdict
fixed when the retained requests are shared. -/
theorem withFreshLabels_tagParity
    {P : Prover} {S : QFHEScheme} {κ L r N : ℕ} [NeZero r] {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family) (hLen : windows.before.length = r*r)
    (hClock : windows.flatten = List.range N)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
    (hReq : p.request = request) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (reply : Str) :
    let q := p.withFreshLabels request fresh
    (∀ (i : Fin windows.before.length) (j : Fin 8),
      nativeSourceLowActiveKeptLabel (family i) (q.raw i).2 j.succ =
        nativeSourceLowActiveKeptLabel (family i) (p.raw i).2 j.succ) →
    rspTagReplyAccepted r ((q.log (r*r)).withCheckedTags r marks a) reply =
      rspTagReplyAccepted r ((p.log (r*r)).withCheckedTags r marks a) reply :=
  p.withFreshLabels_tagParity_of_requests hLen hClock hKeep request fresh (congrArg sourceRequestPrepares hReq)
    (fun i j => congrArg (fun f => sourceRequestAxes (f (windows.before.get i).2) j.succ) hReq.symm) marks a reply

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
