import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalOrder
import Theorems.Lem_QSampVerif_RSPMBQCReplayTail
import Theorems.Lem_QSampVerif_NativeAdaptiveCounterfactual
import Theorems.Lem_QSampVerif_MBQCCopyReplayPrefix

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9600

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows
private def emptyCopy : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩

/-- The original replayed long pad on one of the completed native
graph rows, fixed before the first conversion command is sent. -/
noncomputable def mbqcOriginalTerminalReplayKey (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (before : Transcript) (row : Rows plans) : Key :=
  let p := (mbqcVerifierCopies 0 0 0 plans).getD row.1.val emptyCopy
  (p.layout.replay p.choice keys mask V x before).outputKey p.layout.columns row.2.val

/-- The public terminal correction is sent in the exact original
mixed-copy dispatcher order. -/
noncomputable def mbqcOriginalTerminalSend (plans : List MBQCCopyPlan) (τ : Rows plans → ZMod 4) (offset : ℕ) : Str :=
  if h : offset < (mbqcOriginalTerminalSizes plans).sum then
    List.ofFn (MBQCDowngradePorts.correctionBits (τ (mbqcOriginalTerminalSlotEquiv plans ⟨offset,h⟩)))
  else []

/-- Extending a completed preparation transcript by arbitrary terminal
responses leaves all later terminal commands fixed by the original
completed graph pad table. -/
theorem retainedNext_terminal_from_completed (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (before tail : Transcript) (hBefore : before.length = mbqcPlanEdgeRounds plans)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (hTail : tail.length < (mbqcOriginalTerminalSizes plans).sum) :
    let key := mbqcOriginalTerminalReplayKey plans keys mask V x before
    retainedNext plans keys mask V x (before++tail) = mbqcOriginalTerminalSend plans
      (fun row => downgradeCommand (key row).1 (key row).2) tail.length := by
  intro key
  let copies := mbqcVerifierCopies 0 0 0 plans
  let p := mbqcOriginalTerminalSlotEquiv plans ⟨tail.length,hTail⟩
  let C := copies.getD p.1.val emptyCopy
  have hFit : p.1.val < copies.length := by simpa only [copies,mbqcVerifierCopies_length] using p.1.isLt
  let j : Fin copies.length := ⟨p.1.val,hFit⟩
  have hC : C = copies[j] := List.getD_eq_getElem _ _ hFit
  have hMember : C ∈ copies := hC.symm ▸ List.getElem_mem j.isLt
  have hRounds : C.layout.firstRound + (brickworkEdges C.layout.rows C.layout.columns).length ≤ before.length := by
    rw [hBefore]
    simpa only [MBQCVerifierCopy.rounds,Nat.zero_add] using (mbqcVerifierCopies_bounded 0 plans C hMember).2
  have hRows : C.layout.rows = plans[p.1].shape.rows := by
    rw [hC,mbqcVerifierCopies_at_zero]
  have hReport := C.layout.outputKey_take_after_edges C.choice keys mask V x (before++tail) before.length p.2.val
    (hRows.symm ▸ p.2.isLt) hRounds
  rw [List.take_append_length] at hReport
  have hSlot := mbqcOriginalTerminalSlot_eq plans hTail
  have hCopy : (mbqcCopyAtRound (mbqcOriginalTerminalSizes plans) tail.length).1 = p.1.val :=
    (congrArg Prod.fst hSlot).symm
  have hRow : (mbqcCopyAtRound (mbqcOriginalTerminalSizes plans) tail.length).2 = p.2.val :=
    (congrArg Prod.snd hSlot).symm
  rw [retainedNext,mbqcOriginalTerminalSend,dif_pos hTail]
  simp only [List.length_append,hBefore,if_neg (by omega : ¬ mbqcPlanEdgeRounds plans+tail.length < mbqcPlanEdgeRounds plans),
    Nat.add_sub_cancel_left,mbqcOriginalTerminalSizes_actual plans 0 hCols, hCopy,hRow]
  change List.ofFn (MBQCDowngradePorts.correctionBits (downgradeCommand
      ((C.layout.replay C.choice keys mask V x (before++tail)).outputKey C.layout.columns p.2.val).1
      ((C.layout.replay C.choice keys mask V x (before++tail)).outputKey C.layout.columns p.2.val).2)) = _
  rw [← hReport]
  rfl

/-- Replaying the full original terminal suffix with its fixed public
phase tape preserves each complete raw native prover path, including
its full final quantum state. -/
theorem retainedNext_terminal_path (P : Prover) (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (before : Transcript) (hBefore : before.length = mbqcPlanEdgeRounds plans)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) (start : ℕ)
    (a : Path P start (mbqcOriginalTerminalSizes plans).sum) (ψ : QState P.n) :
    let key := mbqcOriginalTerminalReplayKey plans keys mask V x before
    let τ row := downgradeCommand (key row).1 (key row).2
    let k := (mbqcOriginalTerminalSizes plans).sum
    let left := retainedNext plans keys mask V x
    let right (tr : Transcript) := mbqcOriginalTerminalSend plans τ (tr.length-before.length)
    adaptivePath P left start k a before ψ = adaptivePath P right start k a before ψ := by
  intro key τ k left right
  apply adaptivePath_eq_of_prefixCommand P left right start k a before ψ
  intro j hj
  let replies := (adaptiveRecords P left start k a before).map Prod.snd
  have hRep : replies.length = k := by simp only [replies,List.length_map,adaptiveRecords_length]
  have hPrefix : (before++replies).take (before.length+j) = before++replies.take j := by
    simp only [List.take_append,List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  have hLen : (replies.take j).length = j := by rw [List.length_take,hRep,Nat.min_eq_left hj.le]
  change left ((before++replies).take (before.length+j)) = right ((before++replies).take (before.length+j))
  rw [hPrefix]
  have h := retainedNext_terminal_from_completed plans keys mask V x before (replies.take j) hBefore hCols (by rwa [hLen])
  change left (before++replies.take j) = mbqcOriginalTerminalSend plans τ (replies.take j).length at h
  simpa only [right,List.length_append,Nat.add_sub_cancel_left] using h

end QSampVerif.HNTest.RSPMBQCSharedReplay
