import Theorems.Lem_QSampVerif_ProtocolCCZAcceptedLayout
import Theorems.Lem_QSampVerif_RSPNativeWindowFrontReplay

import Theorems.Lem_QSampVerif_RSPLoggedLabelCongruence

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HNTest HonestSourceEval NativeFixedTranscript

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationCoinWidths

private theorem privateTape_getD_eq_of_drop (left right : Str) (start : ℕ)
    (hTape : left.drop start = right.drop start) (j : ℕ) (hj : start ≤ j) :
    left.getD j false = right.getD j false := by
  have h := congrArg (fun tape : Str => tape[j-start]?) hTape
  have hIndex : start+(j-start) = j := by omega
  simp only [List.getElem?_drop] at h
  rw [hIndex] at h
  simp only [List.getD_eq_getElem?_getD,h]

/-- Changing the source tape leaves the original permutation word and
all private run tapes unchanged. -/
theorem protocolPreparationTapes_eq_of_drop (lam : ℕ) (C : TargetCircuit)
    (start boundary : ℕ) (left right : Str) (hBoundary : start ≤ boundary)
    (hTape : left.drop start = right.drop start) :
    protocolPermutationTape lam C boundary left = protocolPermutationTape lam C boundary right ∧
    protocolPreparationRunTapes lam C boundary left = protocolPreparationRunTapes lam C boundary right := by
  have hPermutation : protocolPermutationTape lam C boundary left = protocolPermutationTape lam C boundary right := by
    funext j
    exact privateTape_getD_eq_of_drop left right start hTape _ (by omega)
  have hSegments : indexedTapeSegments boundary (protocolPreparationCoinWidths lam C) left =
      indexedTapeSegments boundary (protocolPreparationCoinWidths lam C) right := by
    unfold indexedTapeSegments
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    exact privateTape_getD_eq_of_drop left right start hTape _ (by omega)
  exact ⟨hPermutation,congrArg List.tail hSegments⟩

/-- The actual preparation roster and its private permutation are read
after the source tape. Changing that earlier prefix preserves the plans. -/
theorem protocolRosterPlansFromTape_eq_of_drop (lam : ℕ) (C : TargetCircuit)
    (start boundary : ℕ) (left right : Str) (hBoundary : start ≤ boundary)
    (hTape : left.drop start = right.drop start) :
    protocolRosterPlansFromTape lam C boundary left = protocolRosterPlansFromTape lam C boundary right := by
  obtain ⟨hPermutation,hRuns⟩ := protocolPreparationTapes_eq_of_drop lam C start boundary left right hBoundary hTape
  unfold protocolRosterPlansFromTape
  rw [hPermutation,hRuns]

/-- The private graph instructions use these decoded plans and the
original pad and sweep mask intervals. -/
structure ProtocolGraphCoinsEq (lam : ℕ) (C : TargetCircuit) (boundary sourceBits : ℕ)
    (leftTape rightTape : Str) : Prop where
  plans : protocolRosterPlansFromTape lam C boundary leftTape = protocolRosterPlansFromTape lam C boundary rightTape
  keys : let n := mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary leftTape)
    mbqcKeyTape leftTape sourceBits n = mbqcKeyTape rightTape sourceBits n
  masks : let n := mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary leftTape)
    mbqcMaskTape leftTape sourceBits n = mbqcMaskTape rightTape sourceBits n

theorem ProtocolGraphCoinsEq.of_drop (lam : ℕ) (C : TargetCircuit) (boundary sourceBits : ℕ)
    (leftTape rightTape : Str) (hBoundary : sourceBits ≤ boundary)
    (hTape : leftTape.drop sourceBits = rightTape.drop sourceBits) :
    ProtocolGraphCoinsEq lam C boundary sourceBits leftTape rightTape := by
  refine ⟨protocolRosterPlansFromTape_eq_of_drop lam C sourceBits boundary leftTape rightTape hBoundary hTape,?_,?_⟩
  all_goals
    dsimp only
    apply congrArg List.ofFn
    funext j
    exact privateTape_getD_eq_of_drop leftTape rightTape sourceBits hTape _ (by omega)

/-- The literal original terminal key bank depends on the source prefix
through its retained axes and labels. The remaining private tape and raw sweep
records determine every terminal pad and its location. -/
theorem protocolCCZRecordedKeys_eq_of_graphCoins (S : QFHEScheme) (V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (leftTape rightTape : Str)
    (left right : Transcript) (p : RSPPublicSetup) :
    let x := commonInput lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let sourceRounds := 2*N+1
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    ProtocolGraphCoinsEq lam C boundary sourceBits leftTape rightTape →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
    protocolCCZRecordedKeys S V lam C boundary leftTape left p =
      protocolCCZRecordedKeys S V lam C boundary rightTape right p := by
  intro x N sourceBits sourceRounds log hCoins hLog hRaw
  let plans := protocolRosterPlansFromTape lam C boundary leftTape
  let m := mbqcPlanVertices plans
  have hPlan : protocolRosterPlansFromTape lam C boundary rightTape = plans := hCoins.plans.symm
  have hKeys : mbqcKeyTape leftTape sourceBits m = mbqcKeyTape rightTape sourceBits m := hCoins.keys
  have hMasks : mbqcMaskTape leftTape sourceBits m = mbqcMaskTape rightTape sourceBits m := hCoins.masks
  unfold protocolCCZRecordedKeys
  change _ = _
  simp only [hPlan]
  change ((List.range _).map (mbqcTerminalKeyAt _ _
          (rspMBQCKeyList (log leftTape left) m (mbqcKeyTape leftTape sourceBits m))
          (mbqcMaskTape leftTape sourceBits m) V x left)) =
    ((List.range _).map (mbqcTerminalKeyAt _ _
          (rspMBQCKeyList (log rightTape right) m (mbqcKeyTape rightTape sourceBits m))
          (mbqcMaskTape rightTape sourceBits m) V x right))
  rw [← hKeys,← hMasks]
  rw [← rspMBQCKeyList_eq_of_computationLabels (log leftTape left) (log rightTape right) m
    (mbqcKeyTape leftTape sourceBits m) hLog]
  exact mbqcTerminalKeyLog_eq_of_sourceLog sourceRounds plans _ _ V x left right hRaw

/-- Exact private tape equality supplies the same decoded graph coins
for the original recorded key bank. -/
theorem protocolCCZRecordedKeys_eq_of_computationLabels (S : QFHEScheme) (V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (leftTape rightTape : Str)
    (left right : Transcript) (p : RSPPublicSetup) :
    let x := commonInput lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let sourceRounds := 2*N+1
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    sourceBits ≤ boundary →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
    protocolCCZRecordedKeys S V lam C boundary leftTape left p =
      protocolCCZRecordedKeys S V lam C boundary rightTape right p := by
  intro x N sourceBits sourceRounds log hBoundary hTape
  exact protocolCCZRecordedKeys_eq_of_graphCoins S V lam C boundary leftTape rightTape left right p
    (ProtocolGraphCoinsEq.of_drop lam C boundary sourceBits leftTape rightTape hBoundary hTape)

/-- Equality of all original retained labels implies the same recorded key bank. -/
theorem protocolCCZRecordedKeys_eq_of_retainedLabels (S : QFHEScheme) (V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (leftTape rightTape : Str)
    (left right : Transcript) (p : RSPPublicSetup) :
    let x := commonInput lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let sourceRounds := 2*N+1
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    sourceBits ≤ boundary →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).retainedLabels = (log rightTape right).retainedLabels →
    (∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
    protocolCCZRecordedKeys S V lam C boundary leftTape left p =
      protocolCCZRecordedKeys S V lam C boundary rightTape right p := by
  intro x N sourceBits sourceRounds log hBoundary hTape hLog hRaw
  exact protocolCCZRecordedKeys_eq_of_computationLabels S V lam C boundary leftTape rightTape left right p
    hBoundary hTape (rspComputationLabels_eq_of_retainedLabels (log leftTape left) (log rightTape right) hLog) hRaw

/-- The literal original terminal key bank depends on the source prefix
only through its verifier log. The remaining private tape and raw sweep
records determine every terminal pad and its location. -/
theorem protocolCCZRecordedKeys_eq_of_sourceLog (S : QFHEScheme) (V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (leftTape rightTape : Str)
    (left right : Transcript) (p : RSPPublicSetup) :
    let x := commonInput lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let sourceRounds := 2*N+1
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    sourceBits ≤ boundary →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    log leftTape left = log rightTape right →
    (∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
    protocolCCZRecordedKeys S V lam C boundary leftTape left p =
      protocolCCZRecordedKeys S V lam C boundary rightTape right p := by
  intro x N sourceBits sourceRounds log hBoundary hTape hLog hRaw
  exact protocolCCZRecordedKeys_eq_of_retainedLabels S V lam C boundary leftTape rightTape left right p
    hBoundary hTape (congrArg RSPAttemptLog.retainedLabels hLog) hRaw

end QSampVerif.TriorthogonalCCZ
