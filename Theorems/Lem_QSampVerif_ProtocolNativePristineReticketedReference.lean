import Theorems.Lem_QSampVerif_ProtocolNativePristineSharedRawReference

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 15300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

private theorem sourceReticketReferenceAux_side
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hFull : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (right : Bool) :
    ({path.orientationHistory hFull hKeep input hInput right with copied := copied}).computationReferenceAux marks tags =
      ({path.orientationHistory hFull hKeep input hInput false with copied := copied}).computationReferenceAux marks tags := by
  let left := {path.orientationHistory hFull hKeep input hInput right with copied := copied}
  let base := {path.orientationHistory hFull hKeep input hInput false with copied := copied}
  have hInputEq : left.input = base.input := rfl
  have hOrientation : left.orientation marks = base.orientation marks := by
    funext v
    unfold NativeSourceOrientationHistory.orientation
    rfl
  have hLabels (p : RSPTagVertex r × Fin 8) : left.labels marks tags p.1 p.2.succ =
      base.labels marks tags p.1 p.2.succ := by
    by_cases h : p.1 ∈ marks
    · simp only [NativeSourceOrientationHistory.labels,if_pos h]
    · simp only [NativeSourceOrientationHistory.labels,if_neg h,Fin.cons_succ]
      rfl
  exact left.computationReferenceAux_eq base marks tags hInputEq hOrientation hLabels

/-- The normalized rectangle at a reticketed first axis has the same
original source score and the same source reference as its baseline
physical record. Only the original rectangular operator changes. -/
def NativeSourceOriginalGraphAxisReferenceReticketOnSchedule {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (pick : ℕ → Bool) : Prop :=
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (base : NativeSourceLowFixedPath P S κ L windows family)
      (hFull : windows.before.length = r*r) (hSlot : m ≤ windows.before.length)
      (hKeep : r*r ≤ (base.log (r*r)).retained.length)
      (hRequest : base.request = rspIndexedRequest calibration defect modes coins)
      (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (copied : Fin (r*r) → Bool) (right : Bool)
      (tickets : Fin m → (Qubits 2 × Bool) × Qubits 4) (answer : Fin windows.before.length → Bool),
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let request := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets coins)
    let refill := base.withFreshLabels request (base.computationReplies answer)
    ∀ (hRefill : r*r ≤ (refill.log (r*r)).retained.length),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X : NativeSourceOrientationHistory S κ L P.n r I :=
      {base.orientationHistory hFull hKeep input hInput false with copied := copied}
    let Y : NativeSourceOrientationHistory S κ L P.n r I :=
      {refill.orientationHistory hFull hRefill input hInput right with copied := copied}
    let T : Density P.n (r*r) := cast (congrArg (Density P.n) hFull) refill.trailing.2
    nativeSourceOriginalGraphAxisReference refill hFull hRefill marks tags copied calibration defect right =
      if rspAttemptChecks calibration defect (r*r) ((base.log (r*r)).withCheckedTags r marks tags) then
        ∑ j, refMass (liveReference (RSPTagVertex r → Bool) (X.computationReferenceAux marks tags))
          (Y.computationReferenceOperator marks T j)
      else 0

set_option cleanup.letToHave false in
theorem nativeSourceOriginalGraphAxisReference_reticketOnSchedule {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (pick : ℕ → Bool)
    (hPick : rspIndexedChoice calibration modes.length defect coins = pick) :
    NativeSourceOriginalGraphAxisReferenceReticketOnSchedule (N := N) (r := r) (m := m) P calibration defect modes coins pick := by
  unfold NativeSourceOriginalGraphAxisReferenceReticketOnSchedule
  intro windows family base hFull hSlot hKeep hRequest marks tags copied right tickets answer hFit site request refill hRefill
    input hInput I X Y T
  have hBefore : sourceRequestPrepares base.request = pick :=
    (congrArg sourceRequestPrepares hRequest).trans ((nativeSourceIndexedRequest_prepares calibration defect modes coins).trans hPick)
  have hAfter : sourceRequestPrepares request = pick :=
    (nativeSourceIndexedRequest_prepares calibration defect modes (originalGraphReticketCoins site tickets coins)).trans hPick
  have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares base.request) (r*r) N := by
    rw [hBefore]
    exact (rspSourceKeepWindows_spec pick (r*r) N).1
  have hClock : windows.flatten = List.range N := (rspSourceKeepWindows_spec pick (r*r) N).2
  have hTest (j : ℕ) (hj : sourceRequestPrepares base.request j = false) : base.request j = request j := by
    have hAway : j ∉ Set.range site := by
      rintro ⟨a,ha⟩
      have hAt : site a ∈ rspKeptIndices pick (r*r) N := List.getElem_mem (a.isLt.trans_le hFit)
      have hYes := (List.mem_filter.mp (List.mem_of_mem_take hAt)).2
      rw [hBefore,← ha,hYes] at hj
      contradiction
    exact (congrFun hRequest j).trans (originalGraphReticket_request_off calibration defect modes site tickets coins j hAway).symm
  have hAxes (i : Fin windows.before.length) (j : Fin 8) :
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (base.request (windows.before.get i).2) j.succ := by
    let clock := (windows.before.get i).2
    let old := rspIndexedRequest calibration defect modes coins
    have h := originalGraphReticket_request calibration defect modes site tickets coins clock
    change request clock = (match old clock with
      | .test t => .test t
      | .prepare axes => .prepare (Fin.cons _ (Fin.tail axes))) at h
    change sourceRequestAxes (request clock) j.succ = sourceRequestAxes (base.request clock) j.succ
    rw [h,hRequest]
    change _ = sourceRequestAxes (old clock) j.succ
    cases old clock <;> rfl
  have hGuard := base.withComputationReplies_guards calibration defect hFull hClock hSchedule request answer
    (hBefore.trans hAfter.symm) hTest hAxes marks tags
  have hAux := (base.withComputationReplies_referenceAux hFull hClock hSchedule request answer
    (hBefore.trans hAfter.symm) hAxes marks tags input hInput copied right hKeep hRefill).2
  have hSame : Y.computationReferenceAux marks tags = X.computationReferenceAux marks tags :=
    hAux.trans (sourceReticketReferenceAux_side base hFull hKeep input hInput marks tags copied right)
  unfold nativeSourceOriginalGraphAxisReference
  dsimp only
  change (if rspAttemptChecks calibration defect (r*r) ((refill.log (r*r)).withCheckedTags r marks tags) then
    ∑ j, refMass (liveReference (RSPTagVertex r → Bool) (Y.computationReferenceAux marks tags))
      (Y.computationReferenceOperator marks T j) else 0) = _
  rw [hGuard.1,hSame]

abbrev NativeSourceOriginalGraphAxisReferenceReticket {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) : Prop :=
  NativeSourceOriginalGraphAxisReferenceReticketOnSchedule (N := N) (r := r) (m := m) P calibration defect modes coins
    (rspIndexedChoice calibration modes.length defect coins)

/-- Read the new physical rectangle on the original source
keep schedule before Bell. -/
theorem nativeSourceOriginalGraphAxisReference_reticket {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) :
    NativeSourceOriginalGraphAxisReferenceReticket (N := N) (r := r) (m := m) P calibration defect modes coins :=
  nativeSourceOriginalGraphAxisReference_reticketOnSchedule P calibration defect modes coins
    (rspIndexedChoice calibration modes.length defect coins) rfl

/-- The same checked private tag table gives the same workspace
reference for the physical source rectangles across ranked rosters. -/
theorem nativeSourceComputationReferenceAux_of_checkedTags {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
    {I : Fin (r*r) → Type} (left right : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hInput : left.input = right.input) (hOrientation : left.orientation marks = right.orientation marks)
    (hTags : rspTagPrivateLabel r (left.log.withCheckedTags r marks tags) =
      rspTagPrivateLabel r (right.log.withCheckedTags r marks tags)) :
    left.computationReferenceAux marks tags = right.computationReferenceAux marks tags := by
  refine left.computationReferenceAux_eq right marks tags hInput hOrientation fun p => ?_
  by_cases h : p.1 ∈ marks
  · simp only [NativeSourceOrientationHistory.labels,if_pos h]
  · simpa only [NativeSourceOrientationHistory.labels,if_neg h,Fin.cons_succ] using congrFun hTags (p.1,p.2)

end QSampVerif.HNTest.NativeMeasurement
