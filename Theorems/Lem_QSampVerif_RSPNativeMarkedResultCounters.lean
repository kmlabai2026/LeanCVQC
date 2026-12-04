import Theorems.Lem_QSampVerif_RSPNativeMarkedStaticPolicy

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedOutcome

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The stopped policy computes the original failure and abort
transition, including tests and surplus keeps after the roster. -/
theorem markedPolicyValues_indexedCounters
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str)
    (tape : RSPMarkedTape modes.length) (bad expectedBad : ℕ → Bool) (i : ℕ) (right : Bool) :
    let counts := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i (counts i).keeps.val
    let policy := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins tape i)
    (policy 0 && !!bad i) = report.countedFailure (counts i) ∧
      ((counts i).aborted || ((policy 0 && ((!bad i) == expectedBad i)) || policy 1)) = (counts (i+1)).aborted := by
  intro counts report policy
  have hAdvance : counts (i + 1) = report.advance (counts i) := rfl
  rw [hAdvance]
  by_cases hKeep : rspIndexedChoice C₀ modes.length d coins i = true
  · let old := counts i
    let kept := rspIndexedMarkedKept C₀ modes.length d coins i
    let marked := SourceCounters.nextTapeMark tape.marks old.keeps.val
    let family := tape.familyAt old.keeps.val
    let sub := sourceSubstitution old.marks.val d marked family
    have hReport : report = .keep marked family (bad i) (expectedBad i) := by
      change (if rspIndexedChoice C₀ modes.length d coins i then _ else _) = _
      rw [if_pos hKeep]
    have hKeepCount := (rspIndexedMarkedCounters_log decode C₀ d modes coins reply tape bad expectedBad i).1
    have hKept : kept = min modes.length old.keeps.val := by
      change (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length = _
      rw [rspKeptIndices_count,← hKeepCount]
    have hMark := (rspIndexedMarkedCounters_tape decode C₀ d modes coins reply tape bad expectedBad i).1
    have hSub : policy = markedPolicyRecord right sub := by
      change markedPolicyRecord right (if rspIndexedChoice C₀ modes.length d coins i then tape.substitution d kept else .real) = _
      rw [if_pos hKeep,tape.substitution_online old kept hKept hMark]
      by_cases h : old.keeps.val < modes.length
      · rw [dif_pos h]
        simp only [sub,marked,family,SourceCounters.nextTapeMark,RSPMarkedTape.familyAt,dif_pos h]
      · rw [dif_neg h]
        have hf : marked = false := by simp [marked,SourceCounters.nextTapeMark,h]
        by_cases hBelow : old.marks.val < d <;> simp [sub,hf,sourceSubstitution,hBelow,markedPolicyRecord]
    dsimp only [sub] at hSub
    rw [hReport,hSub]
    have hWrongSide : ((!bad i) == expectedBad i) = (bad i != expectedBad i) := by
      cases bad i <;> cases expectedBad i <;> rfl
    change (markedPolicyRecord right (sourceSubstitution old.marks.val d marked family) 0 && !!bad i) =
        (SourceMarkedReport.keep marked family (bad i) (expectedBad i)).countedFailure old ∧
      (old.aborted || ((markedPolicyRecord right (sourceSubstitution old.marks.val d marked family) 0 &&
        ((!bad i) == expectedBad i)) || markedPolicyRecord right (sourceSubstitution old.marks.val d marked family) 1)) =
        ((SourceMarkedReport.keep marked family (bad i) (expectedBad i)).advance old).aborted
    cases hSubstitution : sourceSubstitution old.marks.val d marked family <;>
      simp [markedPolicyRecord,SourceMarkedReport.countedFailure,SourceMarkedReport.advance,
        SourceMarkedReport.newAbort,hSubstitution,hWrongSide]
  · have hReport : report = .test (rspIndexedWin decode C₀ d modes coins reply i) := by
      change (if rspIndexedChoice C₀ modes.length d coins i then _ else _) = _
      rw [if_neg hKeep]
    have hPolicy : policy = markedPolicyRecord right .real := by
      change markedPolicyRecord right (if rspIndexedChoice C₀ modes.length d coins i then _ else _) = _
      rw [if_neg hKeep]
    rw [hReport,hPolicy]
    simp [markedPolicyRecord,SourceMarkedReport.countedFailure,SourceMarkedReport.advance,SourceMarkedReport.newAbort]

/-- The installed policy bits implement the original stopped counter
update on the physical basis record. -/
theorem markedResultBasis_indexedCounters {m : ℕ} (R : Layout m) (x : Qubits m)
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str)
    (tape : RSPMarkedTape modes.length) (bad expectedBad : ℕ → Bool) (i : ℕ) (right : Bool)
    (hGood : x (R .good) = !bad i) (hBad : x (R .expectedBad) = expectedBad i)
    (hFailure : x (R .failure) = false) (hWrong : x (R .wrong) = false)
    (hNow : x (R .abortNow) = false) (hNext : x (R .abortNext) = false) :
    let counts := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i (counts i).keeps.val
    let policy := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins tape i)
    x (R .active) = policy 0 → x (R .missing) = policy 1 →
    x (R .priorAbort) = (counts i).aborted →
    (resultBasis R x) (R .failure) = report.countedFailure (counts i) ∧
      (resultBasis R x) (R .abortNext) = (counts (i+1)).aborted := by
  intro counts report policy hA hM hAb
  obtain ⟨hF,hAbNext⟩ := resultBasis_read R x hFailure hWrong hNow hNext
  rw [hF,hAbNext,hGood,hBad,hA,hM,hAb]
  exact markedPolicyValues_indexedCounters decode C₀ d modes coins reply tape bad expectedBad i right

/-- The same failure and abort update is readable after the G/B flag is
copied out and arbitrary continuation overwrites the local chart. -/
theorem markedReportedBasis_indexedCounters {n m : ℕ} (R : MarkedKeepLayout n m)
    (x : Qubits m) (z : Qubits (regularTagWidth n)) (b : Bool)
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str)
    (tape : RSPMarkedTape modes.length) (bad expectedBad : ℕ → Bool) (i : ℕ) (right : Bool)
    (hGood : b = !bad i) (hBad : x (R.outcome .expectedBad) = expectedBad i)
    (hFailure : x (R.outcome .failure) = false) (hWrong : x (R.outcome .wrong) = false)
    (hNow : x (R.outcome .abortNow) = false) (hNext : x (R.outcome .abortNext) = false) :
    let counts := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i (counts i).keeps.val
    let policy := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins tape i)
    let y := Steane.replaceBits R.defect.data (R.reportedBasis x b) z
    x (R.outcome .active) = policy 0 → x (R.outcome .missing) = policy 1 →
    x (R.outcome .priorAbort) = (counts i).aborted →
    y R.history = b ∧ y (R.outcome .failure) = report.countedFailure (counts i) ∧
      y (R.outcome .abortNext) = (counts (i+1)).aborted := by
  intro counts report policy y hA hM hAb
  let a := Function.update x (R.outcome .good) b
  have hOff (w : Wire) (hw : w ≠ .good) : a (R.outcome w) = x (R.outcome w) :=
    Function.update_of_ne (R.outcome.injective.ne hw) b x
  have h := markedResultBasis_indexedCounters R.outcome a decode C₀ d modes coins reply tape bad expectedBad i right
    ((Function.update_self _ _ _).trans hGood) ((hOff _ (by decide)).trans hBad)
    ((hOff _ (by decide)).trans hFailure) ((hOff _ (by decide)).trans hWrong)
    ((hOff _ (by decide)).trans hNow) ((hOff _ (by decide)).trans hNext)
    ((hOff _ (by decide)).trans hA) ((hOff _ (by decide)).trans hM) ((hOff _ (by decide)).trans hAb)
  have hReport : R.reportedBasis x b = Function.update (resultBasis R.outcome a) R.history b := by
    change Function.update (resultBasis R.outcome (Function.update x (R.defect.data (retainedDefectWire n)) b)) R.history b = _
    rw [← R.outcomeGood]
  change Steane.replaceBits R.defect.data (R.reportedBasis x b) z R.history = b ∧ _
  rw [show y = Steane.replaceBits R.defect.data (R.reportedBasis x b) z from rfl,hReport]
  rw [Steane.replaceBits_outside _ _ _ _ R.historyOffData,Function.update_self,
    Steane.replaceBits_outside _ _ _ _ (R.outcomeOff .failure (by decide)),
    Steane.replaceBits_outside _ _ _ _ (R.outcomeOff .abortNext (by decide)),
    Function.update_of_ne (R.historyOffOutcome .failure).symm,Function.update_of_ne (R.historyOffOutcome .abortNext).symm]
  exact ⟨rfl,h⟩

end QSampVerif.HNTest.NativeLabel
