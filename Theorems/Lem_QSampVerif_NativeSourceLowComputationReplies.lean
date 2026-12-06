import Theorems.Lem_QSampVerif_NativeSourceComputationReplayGuard
import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationReference
import Theorems.Lem_QSampVerif_NativeSourceLowPathOrientation

set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 3100000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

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

/-- The source reference used by both physical graph arms carries the
same original tag and input density across first-port reticketing. -/
theorem withComputationReplies_referenceAux (p : NativeSourceLowFixedPath P S κ L windows family)
    {r N : ℕ} [NeZero r] (hFull : windows.before.length = r*r) (hClock : windows.flatten = List.range N)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N)
    (request : ℕ → RSPAttemptRequest) (answer : Fin windows.before.length → Bool)
    (hReq : sourceRequestPrepares p.request = sourceRequestPrepares request)
    (hAxes : ∀ (i : Fin windows.before.length) (j : Fin 8),
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (p.request (windows.before.get i).2) j.succ)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (copied : Fin (r*r) → Bool)
    (side : Bool) :
    let q := p.withFreshLabels request (p.computationReplies answer)
    ∀ (hp : r*r ≤ (p.log (r*r)).retained.length) (hq : r*r ≤ (q.log (r*r)).retained.length),
    let left := {p.orientationHistory hFull hp input hInput side with copied := copied}
    let right := {q.orientationHistory hFull hq input hInput side with copied := copied}
    (∀ v (j : Fin 8), right.graphLabels marks a v j.succ = left.graphLabels marks a v j.succ) ∧
      right.computationReferenceAux marks a = left.computationReferenceAux marks a := by
  intro q hp hq left right
  have hTags := p.withFreshLabels_tagLabels_of_requests hFull hClock hKeep request (p.computationReplies answer)
    hReq hAxes marks a (by
      intro i j
      rw [p.withComputationReplies_label request answer i]
      split <;> rfl)
  have hLabel (v : RSPTagVertex r) (j : Fin 8) : right.labels marks a v j.succ = left.labels marks a v j.succ := by
    by_cases hv : v ∈ marks
    · simp only [NativeSourceOrientationHistory.labels,if_pos hv]
    · simp only [NativeSourceOrientationHistory.labels,if_neg hv,Fin.cons_succ]
      exact congrFun hTags (v,j)
  exact ⟨hLabel,right.computationReferenceAux_eq left marks a rfl rfl (fun x => hLabel x.1 x.2)⟩

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
