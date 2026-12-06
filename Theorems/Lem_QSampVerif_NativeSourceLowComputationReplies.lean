import Theorems.Lem_QSampVerif_NativeSourceComputationReplayGuard

set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 3100000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

variable {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
variable {family : Fin windows.before.length → Option SourceDefectFamily}

/-- Refill the pristine first replies of one original fixed raw source
cell. Its measured marked replies and all tag answers stay in the
original raw and private tag coordinates. -/
noncomputable def computationReplies (p : NativeSourceLowFixedPath P S κ L windows family)
    (answer : Fin windows.before.length → Bool) : ∀ i, NativeSourceLowFreshLabel (family i) := fun i =>
  if h : family i = none then
    cast (congrArg NativeSourceLowFreshLabel h.symm)
      (Fin.cons (answer i) (Fin.tail (nativeSourceLowActiveKeptLabel (family i) (p.raw i).2)))
  else (nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family p.raw).2 i

/-- The new first reply in a pristine cell and every original tag
reply are read from their exact physical retained row. -/
theorem withComputationReplies_label (p : NativeSourceLowFixedPath P S κ L windows family)
    (request : ℕ → RSPAttemptRequest) (answer : Fin windows.before.length → Bool) (i : Fin windows.before.length) :
    let q := p.withFreshLabels request (p.computationReplies answer)
    let old := nativeSourceLowActiveKeptLabel (family i) (p.raw i).2
    nativeSourceLowActiveKeptLabel (family i) (q.raw i).2 =
      if family i = none then Fin.cons (answer i) (Fin.tail old) else old := by
  intro q old
  by_cases hFamily : family i = none
  ·
    rw [if_pos hFamily]
    have h := p.withFreshLabels_raw_label request (p.computationReplies answer) i hFamily
    change nativeSourceLowActiveKeptLabel (family i) (q.raw i).2 =
      cast (congrArg NativeSourceLowFreshLabel hFamily) (p.computationReplies answer i) at h
    rw [h]
    simp only [computationReplies,dif_pos hFamily,cast_cast,cast_eq]
    rfl
  ·
    have hMarked : (family i).isSome = true := by cases h : family i <;> simp_all
    rw [if_neg hFamily]
    exact congrArg (fun word => nativeSourceLowActiveKeptLabel (family i) word.2)
      (p.withFreshLabels_raw_marked request (p.computationReplies answer) i hMarked)

/-- Reticketing first requests and replies preserves all guards used
by the original post-source Bell and graph instruments. -/
theorem withComputationReplies_guards (p : NativeSourceLowFixedPath P S κ L windows family)
    {r N : ℕ} [NeZero r] (calibration defect : ℕ)
    (hFull : windows.before.length = r*r) (hClock : windows.flatten = List.range N)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N)
    (request : ℕ → RSPAttemptRequest) (answer : Fin windows.before.length → Bool)
    (hReq : sourceRequestPrepares p.request = sourceRequestPrepares request)
    (hTest : ∀ j, sourceRequestPrepares p.request j = false → p.request j = request j)
    (hAxes : ∀ (i : Fin windows.before.length) (j : Fin 8),
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (p.request (windows.before.get i).2) j.succ)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    let q := p.withFreshLabels request (p.computationReplies answer)
    let left := (p.log (r*r)).withCheckedTags r marks tags
    let right := (q.log (r*r)).withCheckedTags r marks tags
    rspAttemptChecks calibration defect (r*r) right = rspAttemptChecks calibration defect (r*r) left ∧
    rspVerifierTagMessage r right = rspVerifierTagMessage r left ∧
    ∀ reply, rspTagReplyAccepted r right reply = rspTagReplyAccepted r left reply := by
  intro q left right
  have h := p.withFreshLabels_score_bellQuestion_of_requests calibration defect (r*r) N r hClock hKeep request
    (p.computationReplies answer) hReq hTest
  refine ⟨?_,?_,?_⟩
  · simp only [left,right,RSPAttemptLog.withCheckedTags_score]
    exact h.1
  · simp only [left,right,RSPAttemptLog.withCheckedTags_question]
    exact h.2
  · intro reply
    apply p.withFreshLabels_tagParity_of_requests hFull hClock hKeep request (p.computationReplies answer)
      hReq hAxes marks tags reply
    intro i j
    rw [p.withComputationReplies_label request answer i]
    split <;> rfl

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
