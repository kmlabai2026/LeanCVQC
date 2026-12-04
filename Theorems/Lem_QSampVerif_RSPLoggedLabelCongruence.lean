import Theorems.Lem_QSampVerif_RSPLoggedPreparedMBQCInput
import Theorems.Lem_QSampVerif_RSPTagTablePredicate

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- Chronological retained axes and answer labels, independent of the
attempt addresses and the discarded source transcript. -/
def RSPAttemptLog.retainedLabels (log : RSPAttemptLog) : List ((Fin 9 → Axis) × Qubits 9) :=
  log.retained.reverse.map fun row => (row.axes,row.label)

/-- Chronological labels of the original computation qubits. -/
abbrev RSPAttemptLog.computationLabels (log : RSPAttemptLog) : List RSPComputationLabel :=
  log.retained.reverse.map rspComputationLabel

theorem rspComputationLabels_eq_of_retainedLabels (left right : RSPAttemptLog)
    (h : left.retainedLabels = right.retainedLabels) :
    left.retained.reverse.map rspComputationLabel = right.retained.reverse.map rspComputationLabel := by
  have he := congrArg (List.map fun row : (Fin 9 → Axis) × Qubits 9 => rspComputationLabel ⟨0,row.1,row.2⟩) h
  simp only [RSPAttemptLog.retainedLabels,List.map_map] at he
  change left.retained.reverse.map rspComputationLabel = right.retained.reverse.map rspComputationLabel at he
  exact he

/-- The logged preparation input is invariant under changing the source
addresses and counters while retaining the same chronological labels. -/
theorem rspLoggedPreparedMBQCInput_eq_of_retainedLabels (sourceRounds first m : ℕ)
    (keyTape maskTape view : Str) (plans : List MBQCCopyPlan) (left right : RSPAttemptLog)
    (h : left.retainedLabels = right.retainedLabels) :
    rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape view plans left =
      rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape view plans right := by
  unfold rspLoggedPreparedMBQCInput
  rw [rspComputationLabels_eq_of_retainedLabels left right h]

theorem rspMBQCKeyList_eq_of_retainedLabels (left right : RSPAttemptLog) (m : ℕ) (tape : Str)
    (h : left.retainedLabels = right.retainedLabels) :
    rspMBQCKeyList left m tape = rspMBQCKeyList right m tape := by
  unfold rspMBQCKeyList
  rw [rspComputationLabels_eq_of_retainedLabels left right h]

theorem rspMBQCKeyList_eq_of_computationLabels (left right : RSPAttemptLog) (m : ℕ) (tape : Str)
    (h : left.computationLabels = right.computationLabels) :
    rspMBQCKeyList left m tape = rspMBQCKeyList right m tape := by
  unfold rspMBQCKeyList
  change left.retained.reverse.map rspComputationLabel = right.retained.reverse.map rspComputationLabel at h
  rw [h]

/-- The private Bell parity table depends only on the retained tagged
axes and labels. -/
theorem rspTagPrivateLabel_eq_of_retainedLabels (r : ℕ) (left right : RSPAttemptLog)
    (h : left.retainedLabels = right.retainedLabels) :
    rspTagPrivateLabel r left = rspTagPrivateLabel r right := by
  funext p
  let index := p.1.1.val*r+p.1.2.val
  let field (a : (Fin 9 → Axis) × Qubits 9) := (a.1 p.2.succ,a.2 p.2.succ)
  have hAt (log : RSPAttemptLog) :
      rspTagPrivateLabel r log p = (log.retainedLabels[index]?.map field).getD (Z,false) := by
    unfold RSPAttemptLog.retainedLabels rspTagPrivateLabel
    change (match log.retained.reverse[index]? with
      | none => (Z,false)
      | some kept => (kept.axes p.2.succ,kept.label p.2.succ)) = _
    rw [List.getElem?_map]
    cases log.retained.reverse[index]? <;> rfl
  rw [hAt left,hAt right,h]

theorem rspTagPrivateTable_eq_of_retainedLabels (r : ℕ) [NeZero r] (left right : RSPAttemptLog)
    (h : left.retainedLabels = right.retainedLabels) :
    rspTagPrivateTable r (rspTagPrivateLabel r left) = rspTagPrivateTable r (rspTagPrivateLabel r right) :=
  congrArg (rspTagPrivateTable r) (rspTagPrivateLabel_eq_of_retainedLabels r left right h)

theorem rspTagReplyAccepted_eq_of_retainedLabels (r : ℕ) [NeZero r] (left right : RSPAttemptLog) (raw : Str)
    (h : left.retainedLabels = right.retainedLabels) :
    rspTagReplyAccepted r left raw = rspTagReplyAccepted r right raw := by
  unfold rspTagReplyAccepted
  rw [rspTagPrivateLabel_eq_of_retainedLabels r left right h]

end QSampVerif.HNTest
