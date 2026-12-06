import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourRootPadSplit
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPartition
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedGeometry

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical

noncomputable section

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Four (lam : ℕ) (C : TargetCircuit) := Fin (fourPreparationJobIndices (Jobs lam C)).length

abbrev TargetOriginalFourOtherJob (v depth lam : ℕ) (C : TargetCircuit) :=
  {j : Four lam C // j ∉ Set.range (targetOriginalFourRootJobs v depth lam C)}

/-- Every remaining original Four root contributes its own native packet coordinates. -/
abbrev TargetOriginalFourOtherPacket (v depth lam : ℕ) (C : TargetCircuit) :=
  Σ j : TargetOriginalFourOtherJob v depth lam C,
    Fin ((Jobs lam C)[originalRosterJobIndex (Jobs lam C) j.val].logicalWires)

private theorem targetOriginalCCZAux_jobRecord {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) :
    (Jobs lam C)[targetInstructionRosterBase lam C i.val.val+p.jobOffset]? = some p.kind := by
  cases h : (compiledTargetWord lam C)[i.val] with
  | h z =>
    have hi := i.property
    rw [h] at hi
    exact (hi rfl).elim
  | ccz a b c => exact targetCCZAuxRosterJob lam C i.val a b c p h

theorem targetOriginalCCZAux_inInterval {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) :
    targetCCZRosterInterval i (targetInstructionRosterBase lam C i.val.val+p.jobOffset) := by
  let k := targetInstructionRosterBase lam C i.val.val
  change k ≤ k+p.jobOffset ∧ k+p.jobOffset < targetInstructionRosterBase lam C (i.val.val+1)
  have h := targetInstructionRosterBase_succ lam C i.val
  have hTag : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i.val] = true := Bool.eq_true_of_not_eq_false i.property
  dsimp only at h
  rw [hTag,gatePreparationJobs,List.length_append] at h
  have hp := (List.getElem?_eq_some_iff.mp p.rosterKind).choose
  rw [h]
  change k ≤ k+p.jobOffset ∧ k+p.jobOffset < k+_
  omega

/-- The original compiled instruction and fresh-packet label determine the global preparation job. -/
def targetOriginalCCZAuxRosterIndex {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) : Fin (Jobs lam C).length :=
  ⟨targetInstructionRosterBase lam C i.val.val+p.jobOffset,
    (List.getElem?_eq_some_iff.mp (targetOriginalCCZAux_jobRecord i p)).choose⟩

theorem targetOriginalCCZAuxRosterIndex_kind {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) : (Jobs lam C)[targetOriginalCCZAuxRosterIndex i p] = p.kind :=
  (List.getElem?_eq_some_iff.mp (targetOriginalCCZAux_jobRecord i p)).choose_spec

private theorem targetOriginalCCZAuxRosterIndex_nonCCZ {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) : (Jobs lam C)[targetOriginalCCZAuxRosterIndex i p] ≠ .ccz := by
  rw [targetOriginalCCZAuxRosterIndex_kind]
  cases p <;> simp only [TargetCCZAuxPacket.kind,reduceCtorEq,ne_eq,not_false_eq_true]

/-- Each unopened target auxiliary is itself the retained root of the corresponding original Four job. -/
def targetOriginalCCZAuxFourJob {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) : Four lam C :=
  (originalRosterJobEquiv (Jobs lam C)).symm
    ⟨targetOriginalCCZAuxRosterIndex i p,targetOriginalCCZAuxRosterIndex_nonCCZ i p⟩

theorem targetOriginalCCZAuxFourJob_index {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) :
    originalRosterJobIndex (Jobs lam C) (targetOriginalCCZAuxFourJob i p) = targetOriginalCCZAuxRosterIndex i p :=
  congrArg Subtype.val ((originalRosterJobEquiv (Jobs lam C)).apply_symm_apply _)

theorem targetOriginalCCZAuxFourJob_kind {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) :
    (Jobs lam C)[originalRosterJobIndex (Jobs lam C) (targetOriginalCCZAuxFourJob i p)] = p.kind :=
  (congrArg (fun j : Fin (Jobs lam C).length => (Jobs lam C)[j]) (targetOriginalCCZAuxFourJob_index i p)).trans
    (targetOriginalCCZAuxRosterIndex_kind i p)

private theorem targetOriginalCCZAuxFourJob_other (v depth : ℕ) {lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) (p : TargetCCZAuxPacket) :
    targetOriginalCCZAuxFourJob i p ∉ Set.range (targetOriginalFourRootJobs v depth lam C) := by
  rintro ⟨s,hs⟩
  let root := targetOriginalFourRoots v depth lam C s
  have hj : root.1 = targetOriginalCCZAuxRosterIndex i p :=
    (targetOriginalFourRootJobs_job v depth lam C s).symm.trans
      ((congrArg (originalRosterJobIndex (Jobs lam C)) hs).trans (targetOriginalCCZAuxFourJob_index i p))
  have h := targetOriginalCCZAux_inInterval i p
  exact targetOriginalFourRoot_not_inCCZ (a := root) ⟨s,rfl⟩ i (hj ▸ h)

private def targetOriginalCCZAuxPacketIndex (v depth : ℕ) {lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) (p : TargetCCZAuxPacket) : TargetOriginalFourOtherPacket v depth lam C :=
  ⟨⟨targetOriginalCCZAuxFourJob i p,targetOriginalCCZAuxFourJob_other v depth i p⟩,
    Fin.cast (congrArg PreparationTreeKind.logicalWires (targetOriginalCCZAuxFourJob_kind i p).symm) p.row⟩

/-- Every selected fresh target CCZ packet occupies a distinct physical
root coordinate outside the original zero and H target banks. -/
def targetOriginalCCZAuxFourPackets (v depth lam : ℕ) (C : TargetCircuit) :
    TargetCCZIndex lam C × TargetCCZAuxPacket ↪ TargetOriginalFourOtherPacket v depth lam C := by
  refine ⟨fun q => targetOriginalCCZAuxPacketIndex v depth q.1 q.2,?_⟩
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  have hJob := congrArg (fun s : TargetOriginalFourOtherPacket v depth lam C =>
    (originalRosterJobIndex (Jobs lam C) s.1.val).val) h
  have hRow : p.row.val = q.row.val :=
    congrArg (fun s : TargetOriginalFourOtherPacket v depth lam C => s.2.val) h
  change (originalRosterJobIndex (Jobs lam C) (targetOriginalCCZAuxFourJob i p)).val =
    (originalRosterJobIndex (Jobs lam C) (targetOriginalCCZAuxFourJob j q)).val at hJob
  rw [targetOriginalCCZAuxFourJob_index,targetOriginalCCZAuxFourJob_index] at hJob
  change targetInstructionRosterBase lam C i.val.val+p.jobOffset =
    targetInstructionRosterBase lam C j.val.val+q.jobOffset at hJob
  have hGate := targetCCZRosterInterval_unique i j _ (targetOriginalCCZAux_inInterval i p)
    (hJob.symm ▸ targetOriginalCCZAux_inInterval j q)
  subst j
  exact Prod.ext rfl (TargetCCZAuxPacket.jobRow_injective (Prod.ext (Nat.add_left_cancel hJob) hRow))

theorem targetOriginalCCZAuxFourPackets_job (v depth lam : ℕ) (C : TargetCircuit)
    (i : TargetCCZIndex lam C) (p : TargetCCZAuxPacket) :
    (originalRosterJobIndex (Jobs lam C) (targetOriginalCCZAuxFourPackets v depth lam C (i,p)).1.val).val =
      targetInstructionRosterBase lam C i.val.val+p.jobOffset :=
  congrArg Fin.val (targetOriginalCCZAuxFourJob_index i p)

theorem targetOriginalCCZAuxFourPackets_row (v depth lam : ℕ) (C : TargetCircuit)
    (i : TargetCCZIndex lam C) (p : TargetCCZAuxPacket) :
    (targetOriginalCCZAuxFourPackets v depth lam C (i,p)).2.val = p.row.val := rfl

end
end QSampVerif
