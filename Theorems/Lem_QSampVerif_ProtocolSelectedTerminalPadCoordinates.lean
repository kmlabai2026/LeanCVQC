import Theorems.Lem_QSampVerif_ProtocolSelectedTerminalEquality
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalOrder
import Theorems.Lem_QSampVerif_ProtocolTerminalKeyReplay

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord HNTest.NativeMeasurement
open HNTest.RSPMBQCSharedReplay

/-- The disclosed slice of the original wire log is fixed by equality
of its binary key at every selected terminal row. -/
theorem PreparationSelectedTerminalKeysEq.of_pad_coordinates
    {v start : ℕ} (jobs : List PreparationTreeKind) (reveals : List PreparationRevealRow) (plans : List MBQCCopyPlan)
    (left right : List Str)
    (pads pads' : (Σ j : Fin plans.length, Fin plans[j].shape.rows) → ZMod 2 × ZMod 2) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let total := (copies.map MBQCVerifierCopy.terminalRounds).sum
    left.length = total → right.length = total →
    (∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      let pos := preparationRevealCopyOffset reveals i.val+j
      ∃ h : pos < plans.length, (jobs.getD i.val .zero).resourceRows v ≤ plans[pos].shape.rows ∧
        0 < plans[pos].shape.columns) →
    (∀ (j : Fin plans.length) (r : Fin plans[j].shape.rows), 0 < plans[j].shape.columns →
      let slot := mbqcTerminalKeyIndex copies j.val r.val
      left.getD slot [] = [decide ((pads ⟨j,r⟩).1 = 1),decide ((pads ⟨j,r⟩).2 = 1)] ∧
      right.getD slot [] = [decide ((pads' ⟨j,r⟩).1 = 1),decide ((pads' ⟨j,r⟩).2 = 1)]) →
    (∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      ∀ (a : Fin plans.length) (r : Fin plans[a].shape.rows), a.val = preparationRevealCopyOffset reveals i.val+j →
        r.val < (jobs.getD i.val .zero).resourceRows v → pads ⟨a,r⟩ = pads' ⟨a,r⟩) →
    PreparationSelectedTerminalKeysEq v jobs reveals copies left right := by
  intro copies total hLeft hRight hGeometry hSerialize hPads ordinal hOrdinal selection hSelection first count
  let i : Fin jobs.length := ⟨ordinal,hOrdinal⟩
  let pos := preparationRevealCopyOffset reveals i.val+selection
  obtain ⟨hPos,hRows,hCol⟩ := hGeometry i selection hSelection
  let j : Fin plans.length := ⟨pos,hPos⟩
  let d : Fin (dimensions plans).length := ⟨j.val,by simpa only [dimensions,List.length_map] using j.isLt⟩
  have hShape : (dimensions plans)[d] = (plans[j].shape.rows,plans[j].shape.columns) := by
    change (plans.map MBQCCopyPlan.dimensions)[j.val] = _
    rw [List.getElem_map]
    rfl
  have hWidth : 0 < (dimensions plans)[d].2 := by rw [hShape]; exact hCol
  have hSlot (a : ℕ) : mbqcTerminalKeyIndex copies j.val a = first+a := by
    simp only [first,mbqcTerminalKeyIndex,Nat.add_zero,j,pos,i]
  have hLast (a : ℕ) (ha : a < count) : first+a < total := by
    let r : Fin (dimensions plans)[d].1 := ⟨a,by rw [hShape]; exact ha.trans_le hRows⟩
    have he := terminalReplayKeyIndex_lt plans start d hWidth r
    change mbqcTerminalKeyIndex copies j.val a < total at he
    rwa [hSlot] at he
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,hLeft,hRight]
  · intro a ha ha'
    have hRow : a < count := by
      exact (show a < min count (left.length-first) by simpa only [List.length_take,List.length_drop] using ha).trans_le (min_le_left ..)
    have hFitL : first+a < left.length := hLeft ▸ hLast a hRow
    have hFitR : first+a < right.length := hRight ▸ hLast a hRow
    let r : Fin plans[j].shape.rows := ⟨a,hRow.trans_le hRows⟩
    have hRecord := hSerialize j r hCol
    have hEqual := hPads i selection hSelection j r rfl hRow
    have hAt := hRecord.1.trans ((congrArg (fun key : ZMod 2 × ZMod 2 =>
      [decide (key.1 = 1),decide (key.2 = 1)]) hEqual).trans hRecord.2.symm)
    change left.getD (mbqcTerminalKeyIndex copies j.val a) [] = right.getD (mbqcTerminalKeyIndex copies j.val a) [] at hAt
    rw [hSlot,List.getD_eq_getElem _ _ hFitL,List.getD_eq_getElem _ _ hFitR] at hAt
    simpa only [List.getElem_take,List.getElem_drop] using hAt

private theorem selectedTerminalPadCoordinates_fit (v depth bits start : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length) :
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := mbqcVerifierCopies 0 0 start plans
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length →
    ∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      let pos := preparationRevealCopyOffset reveals i.val+j
      ∃ h : pos < plans.length, (jobs.getD i.val .zero).resourceRows v ≤ plans[pos].shape.rows ∧
        0 < plans[pos].shape.columns := by
  intro plans copies reveals hKeys i j hJ pos
  have hSpan : 0+mbqcPlanVertices plans ≤ mbqcPlanVertices plans := by rw [Nat.zero_add]
  obtain ⟨hPos,hShape,_,_⟩ := preparationRosterSelected_fits v depth bits 0 (mbqcPlanVertices plans) start
    π jobs tapes keys hLen hSpan hKeys i j hJ
  change pos < copies.length at hPos
  have hp : pos < plans.length := by simpa only [copies,mbqcVerifierCopies_length] using hPos
  let a : Fin plans.length := ⟨pos,hp⟩
  let copy : Fin copies.length := ⟨pos,hPos⟩
  have hCopy := mbqcVerifierCopies_at_zero start plans copy
  have hRows : (copies[pos]'hPos).layout.rows = plans[a].shape.rows :=
    congrArg (fun p : MBQCVerifierCopy => p.layout.rows) hCopy
  have hColumns : (copies[pos]'hPos).layout.columns = plans[a].shape.columns :=
    congrArg (fun p : MBQCVerifierCopy => p.layout.columns) hCopy
  have hShapeRows : (copies[pos]'hPos).layout.rows = (jobs[i].dimensions v).1 := congrArg Prod.fst hShape
  have hShapeColumns : (copies[pos]'hPos).layout.columns = (jobs[i].dimensions v).2 := congrArg Prod.snd hShape
  have hCols : 0 < plans[a].shape.columns := by
    rw [← hColumns,hShapeColumns]
    simp [PreparationTreeKind.dimensions]
  refine ⟨hp,?_,hCols⟩
  change (jobs.getD i.val .zero).resourceRows v ≤ plans[a].shape.rows
  rw [List.getD_eq_getElem _ _ i.isLt,← hRows,hShapeRows]
  exact (jobs[i]).resourceRows_le v

attribute [local irreducible] protocolScale

/-- Each genuinely selected original resource has the matching graph
copy and the exact number of last-column rows addressed by its job. -/
theorem protocolSelectedTerminalPadCoordinates_fit (lam : ℕ) (C : TargetCircuit)
    (boundary start : ℕ) (tape : Str) (keys : List Str) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let copies := mbqcVerifierCopies 0 0 start plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary tape
    (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length →
    ∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      let pos := preparationRevealCopyOffset reveals i.val+j
      ∃ h : pos < plans.length, (jobs.getD i.val .zero).resourceRows v ≤ plans[pos].shape.rows ∧
        0 < plans[pos].shape.columns := by
  intro μ v plans copies jobs reveals
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := protocolCoinPrecision μ
  let π := protocolPrivatePermutation lam C boundary tape
  let tapes := protocolPreparationRunTapes lam C boundary tape
  exact selectedTerminalPadCoordinates_fit v depth bits start π jobs tapes keys
    (protocolPreparationRunTapes_length lam C boundary tape).symm

end QSampVerif
