import Theorems.Lem_QSampVerif_RSPMBQCFrontNext
import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts
import Theorems.Lem_QSampVerif_MBQCTerminalKeyBank
import Theorems.Lem_QSampVerif_NativeSourceWindowLog
import Theorems.Lem_QSampVerif_RSPLoggedLabelCongruence

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord NativeFixedTranscript

/-- A placed MBQC copy uses only raw replies at or after its own first
round. Earlier source packets are represented by its input keys. -/
theorem mbqcCopyReplay_eq_of_suffix (L : MBQCCopyLayout) (C : MBQCCopyChoice)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str) (left right : Transcript)
    (start : ℕ) (hStart : start ≤ L.firstRound)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    L.replay C keys maskTape V x left = L.replay C keys maskTape V x right := by
  unfold MBQCCopyLayout.replay
  congr 1
  funext row col
  exact hRaw _ (hStart.trans (Nat.le_add_right ..))

/-- For every placed copy the complete replay is fixed by the source
key list, its masks, and the subsequent raw reports. -/
theorem mbqcVerifierCopies_replay_eq_of_suffix (start : ℕ) (plans : List MBQCCopyPlan)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str) (left right : Transcript)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false)
    (i : Fin (mbqcVerifierCopies 0 0 start plans).length) :
    let q := (mbqcVerifierCopies 0 0 start plans)[i]
    q.layout.replay q.choice keys maskTape V x left = q.layout.replay q.choice keys maskTape V x right := by
  intro q
  apply mbqcCopyReplay_eq_of_suffix q.layout q.choice keys maskTape V x left right start _ hRaw
  change start ≤ (mbqcVerifierCopies 0 0 start plans)[i].layout.firstRound
  rw [mbqcVerifierCopies_at_zero start plans i]
  exact Nat.le_add_right ..

/-- After the tag round, the original preparation verifier issues the
same graph or terminal command when the grouped source log, later
replies, and private MBQC tape agree. -/
theorem RSPMBQCFrontNextSpec.message_eq_of_computationLabels {S : QFHEScheme} {setup : Str → Str}
    {V : ClassicalVerifier} {x leftTape rightTape keyTape maskTape : Str}
    {left right : Transcript} {sourceRounds : ℕ} {p : RSPPublicSetup}
    {plans : List MBQCCopyPlan} {leftMsg rightMsg : Str}
    (hLeft : RSPMBQCFrontNextSpec S setup V x leftTape keyTape maskTape left sourceRounds p plans leftMsg)
    (hRight : RSPMBQCFrontNextSpec S setup V x rightTape keyTape maskTape right sourceRounds p plans rightMsg)
    (hValid : p.Valid) (hLeftSetup : setup (V.view x leftTape (left.take sourceRounds)) = p.encode)
    (hRightSetup : setup (V.view x rightTape (right.take sourceRounds)) = p.encode)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hPlans : ∀ q ∈ plans, q.Valid) (hLen : left.length = right.length)
    (hSource : sourceRounds ≤ left.length)
    (hDone : left.length < sourceRounds+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum)
    (hRaw : ∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    p.modes.length ≤ (log leftTape left).retained.length →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    leftMsg = rightMsg := by
  intro log hKeep hLog
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let m := mbqcPlanVertices plans
  let first := sourceRounds+mbqcPlanEdgeRounds plans
  have hKeepRight : p.modes.length ≤ (log rightTape right).retained.length := by
    have he := congrArg List.length hLog
    simp only [RSPAttemptLog.computationLabels,List.length_map,List.length_reverse] at he
    exact he ▸ hKeep
  obtain ⟨hEdgeL,hTerminalL⟩ := (hLeft hValid).2 hLeftSetup hKeep hModes hPlans
  obtain ⟨hEdgeR,hTerminalR⟩ := (hRight hValid).2 hRightSetup hKeepRight hModes hPlans
  have hReplay (i : Fin copies.length) :
      let q := copies[i]
      q.layout.replay q.choice (rspMBQCKeyList (log leftTape left) m keyTape) maskTape V x left =
        q.layout.replay q.choice (rspMBQCKeyList (log rightTape right) m keyTape) maskTape V x right := by
    rw [← rspMBQCKeyList_eq_of_computationLabels (log leftTape left) (log rightTape right) m keyTape hLog]
    exact mbqcVerifierCopies_replay_eq_of_suffix sourceRounds plans _ maskTape V x left right hRaw i
  by_cases hEdge : left.length < first
  · obtain ⟨i,e,hIL,hEL,hML⟩ := hEdgeL hSource hEdge
    obtain ⟨j,f,hIR,hER,hMR⟩ := hEdgeR (by omega) (by omega)
    rw [← hLen] at hIR hER
    have hij : i = j := Fin.ext (hIL.symm.trans hIR)
    subst j
    have hef := Option.some.inj (hEL.symm.trans hER)
    subst f
    rw [hML,hMR,hReplay i]
  · have hFirst : first ≤ left.length := Nat.le_of_not_gt hEdge
    have hWithin : left.length-first < (copies.map MBQCVerifierCopy.terminalRounds).sum := by
      change left.length < first + (copies.map MBQCVerifierCopy.terminalRounds).sum at hDone
      omega
    obtain ⟨i,row,hIL,hML⟩ := hTerminalL hFirst hWithin
    obtain ⟨j,col,hIR,hMR⟩ := hTerminalR (by omega) (by rw [← hLen]; exact hWithin)
    rw [← hLen] at hIR
    have hPair := Prod.mk.inj (hIL.symm.trans hIR)
    have hij : i = j := Fin.ext hPair.1
    subst j
    obtain rfl := hPair.2
    dsimp only at hML hMR
    rw [hML,hMR,hReplay i]

/-- Equality of all original retained labels implies the same preparation command. -/
theorem RSPMBQCFrontNextSpec.message_eq_of_retainedLabels {S : QFHEScheme} {setup : Str → Str}
    {V : ClassicalVerifier} {x leftTape rightTape keyTape maskTape : Str}
    {left right : Transcript} {sourceRounds : ℕ} {p : RSPPublicSetup}
    {plans : List MBQCCopyPlan} {leftMsg rightMsg : Str}
    (hLeft : RSPMBQCFrontNextSpec S setup V x leftTape keyTape maskTape left sourceRounds p plans leftMsg)
    (hRight : RSPMBQCFrontNextSpec S setup V x rightTape keyTape maskTape right sourceRounds p plans rightMsg)
    (hValid : p.Valid) (hLeftSetup : setup (V.view x leftTape (left.take sourceRounds)) = p.encode)
    (hRightSetup : setup (V.view x rightTape (right.take sourceRounds)) = p.encode)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hPlans : ∀ q ∈ plans, q.Valid) (hLen : left.length = right.length)
    (hSource : sourceRounds ≤ left.length)
    (hDone : left.length < sourceRounds+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum)
    (hRaw : ∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    p.modes.length ≤ (log leftTape left).retained.length →
    (log leftTape left).retainedLabels = (log rightTape right).retainedLabels →
    leftMsg = rightMsg := by
  intro log hKeep hLog
  exact hLeft.message_eq_of_computationLabels hRight hValid hLeftSetup hRightSetup hModes hPlans hLen hSource hDone hRaw
    hKeep (rspComputationLabels_eq_of_retainedLabels (log leftTape left) (log rightTape right) hLog)

/-- After the tag round, the original preparation verifier issues the
same graph or terminal command when the grouped source log, later
replies, and private MBQC tape agree. -/
theorem RSPMBQCFrontNextSpec.message_eq_of_sourceLog {S : QFHEScheme} {setup : Str → Str}
    {V : ClassicalVerifier} {x leftTape rightTape keyTape maskTape : Str}
    {left right : Transcript} {sourceRounds : ℕ} {p : RSPPublicSetup}
    {plans : List MBQCCopyPlan} {leftMsg rightMsg : Str}
    (hLeft : RSPMBQCFrontNextSpec S setup V x leftTape keyTape maskTape left sourceRounds p plans leftMsg)
    (hRight : RSPMBQCFrontNextSpec S setup V x rightTape keyTape maskTape right sourceRounds p plans rightMsg)
    (hValid : p.Valid) (hLeftSetup : setup (V.view x leftTape (left.take sourceRounds)) = p.encode)
    (hRightSetup : setup (V.view x rightTape (right.take sourceRounds)) = p.encode)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hPlans : ∀ q ∈ plans, q.Valid) (hLen : left.length = right.length)
    (hSource : sourceRounds ≤ left.length)
    (hDone : left.length < sourceRounds+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum)
    (hRaw : ∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    p.modes.length ≤ (log leftTape left).retained.length →
    log leftTape left = log rightTape right →
    leftMsg = rightMsg := by
  intro log hKeep hLog
  exact hLeft.message_eq_of_retainedLabels hRight hValid hLeftSetup hRightSetup hModes hPlans hLen hSource hDone hRaw
    hKeep (congrArg RSPAttemptLog.retainedLabels hLog)

/-- Source ciphertext history cannot affect the terminal pad record
once the grouped source keys, masks and following raw reports agree. -/
theorem mbqcTerminalKeyAt_eq_of_sourceLog (start : ℕ) (plans : List MBQCCopyPlan)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str)
    (left right : Transcript)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false)
    (slot : ℕ) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let first := start+mbqcPlanEdgeRounds plans
    slot < (copies.map MBQCVerifierCopy.terminalRounds).sum →
    mbqcTerminalKeyAt first copies keys maskTape V x left slot =
      mbqcTerminalKeyAt first copies keys maskTape V x right slot := by
  intro copies first hSlot
  let sizes := copies.map MBQCVerifierCopy.terminalRounds
  let addr := mbqcCopyAtRound sizes slot
  obtain ⟨j,hIndex,_⟩ := mbqcCopyAtRound_within hSlot
  let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
  have hi : addr.1 < copies.length := hIndex.symm ▸ i.isLt
  have hCopy :
      copies.getD addr.1 ⟨⟨0,0,0,0,0⟩,.trap false⟩ = copies[i] := by
    rw [List.getD_eq_getElem _ _ hi]
    congr
  have hPrefix (a : ℕ) (ha : start ≤ a) :
      (((left.take (first+slot)).getD a ([],[])).2.take (V.msgBound x)).getD 0 false =
      (((right.take (first+slot)).getD a ([],[])).2.take (V.msgBound x)).getD 0 false := by
    by_cases h : a < first+slot
    · simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,h,if_true] using hRaw a ha
    · simp [List.getD_eq_getElem?_getD,h]
  have hReplay := mbqcVerifierCopies_replay_eq_of_suffix start plans keys maskTape V x
    (left.take (first+slot)) (right.take (first+slot)) hPrefix i
  unfold mbqcTerminalKeyAt
  dsimp only
  rw [show mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) slot = addr from rfl,hCopy]
  dsimp only at hReplay
  rw [hReplay]

/-- The verifier's complete terminal key log is fixed by the same
grouped source key list and subsequent raw measurements. -/
theorem mbqcTerminalKeyLog_eq_of_sourceLog (start : ℕ) (plans : List MBQCCopyPlan)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str)
    (left right : Transcript)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let first := start+mbqcPlanEdgeRounds plans
    let slots := List.range (copies.map MBQCVerifierCopy.terminalRounds).sum
    slots.map (mbqcTerminalKeyAt first copies keys maskTape V x left) =
      slots.map (mbqcTerminalKeyAt first copies keys maskTape V x right) := by
  intro copies first slots
  apply List.map_congr_left
  intro slot hx
  exact mbqcTerminalKeyAt_eq_of_sourceLog start plans keys maskTape V x left right hRaw slot (List.mem_range.mp hx)

/-- Once the original source tag decision is fixed, the original
preparation verdict is also a function of the grouped source keys and
the rest of the clipped raw measurements. -/
theorem mbqcPreparationChecks_eq_of_sourceLog (start : ℕ) (plans : List MBQCCopyPlan)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str)
    (left right : Transcript)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let copies := mbqcVerifierCopies 0 0 start plans
    (copies.map (fun q => (q.layout.replay q.choice keys maskTape V x left).accepts q.layout.columns)).all id =
      (copies.map (fun q => (q.layout.replay q.choice keys maskTape V x right).accepts q.layout.columns)).all id := by
  intro copies
  apply congrArg (fun flags : List Bool => flags.all id)
  apply List.map_congr_left
  intro q hq
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
  subst q
  exact congrArg (fun r => r.accepts copies[i].layout.columns)
    (mbqcVerifierCopies_replay_eq_of_suffix start plans keys maskTape V x left right hRaw ⟨i,hi⟩)

end QSampVerif.HNTest
