import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRecordedPad

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str} {P : Prover}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {R : NativeCCZRun v depth ambient} {member : Roots R → CCZPublicMembers depth}
variable (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)

private abbrev Pads := R.originalCCZForestSlots lam C past member → Pad (Positions v)

/-- Original future Four order reads are common across the occupied
pad fiber when the original roster order word is fixed. -/
theorem replayBlock_auxOrder_eq
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (p q : Pads (R := R) (C := C) (lam := lam) (past := past) (member := member)) (j : Roots R)
    (hOrders : FourRosterReplay.secrets (L.witness p).layout.tapes =
      FourRosterReplay.secrets (L.witness q).layout.tapes) (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) :
    (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs j).auxOriginalOrder gates reports
      (L.witness p).layout.keyDigits hSlots node a =
    (R.originalCCZReplayBlock (L.witness q).layout L.originalJobs j).auxOriginalOrder gates reports
      (L.witness q).layout.keyDigits hSlots node a := by
  let bp := (L.witness p).layout
  let bq := (L.witness q).layout
  let i := auxJob (before := (R.rootAt j).before) (after := (R.rootAt j).after) node a
  have hP : i.val < (FourRosterReplay.secrets bp.tapes).length := by
    rw [FourRosterReplay.secrets,List.length_map,← bp.tapesLength,← L.originalJobs,(R.rootAt j).jobsEq]
    exact i.isLt
  have hQ : i.val < (FourRosterReplay.secrets bq.tapes).length := hOrders ▸ hP
  change (FourRosterReplay.secrets bp.tapes)[i.val]'hP = (FourRosterReplay.secrets bq.tapes)[i.val]'hQ
  have h : (FourRosterReplay.secrets bp.tapes).getD i.val false =
      (FourRosterReplay.secrets bq.tapes).getD i.val false :=
    congrArg (fun w : List Bool => w.getD i.val false) hOrders
  rwa [List.getD_eq_getElem _ _ hP,List.getD_eq_getElem _ _ hQ] at h

/-- The strict local selected-member predicate reads the original
auxiliary gadget order at the same compiled address. -/
theorem onNode_selected_iff_recordedOrder
    (j : Roots R) (node : CCZTreeNode depth)
    (B : OriginalCCZPhysicalBoundaryFamily R member (R.literalForestNodeEquiv (j,node)).val
      V x start gates reports split tracks lam C) (geom : B.HasGeometry)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (p : Pads (R := R) (C := C) (lam := lam) (past := (R.literalForestNodeEquiv (j,node)).val) (member := member))
    (raw : Path P (start+(R.literalForestNodeEquiv (j,node)).val*Rounds) Rounds)
    (hOrder : (B.witness p).run.orders = FourRosterReplay.secrets (B.witness p).layout.tapes)
    (b : Labels) :
    (onNode R member j node B p raw).selected b ↔
      ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2)
        ((R.originalCCZReplayBlock (B.witness p).layout B.originalJobs j).auxNodeOriginalOrder gates reports
          (B.witness p).layout.keyDigits hSlots node i) := by
  let W := onNode R member j node B p raw
  let A := B.witness p
  let e := R.originalCCZRootIndexEquiv A.run (B.originalJobs.trans A.jobs.symm)
  have he : e j = (geom p).otherRoot j := Fin.ext rfl
  have hLen : (A.run.rootAt (e j)).before.length = (R.rootAt j).before.length := by
    rw [he]
    exact ((geom p).otherRoot_beforeLength j).symm
  have hJob : firstNodeJob (A.run.rootAt (e j)).before node = firstNodeJob (R.rootAt j).before node := by
    unfold firstNodeJob
    rw [hLen]
  have ho (i : Fin 14) : W.order i =
      (R.originalCCZReplayBlock A.layout B.originalJobs j).auxNodeOriginalOrder gates reports A.layout.keyDigits hSlots node i := by
    funext g
    change A.run.orders.getD (cczUseControlJob (firstNodeJob (A.run.rootAt (e j)).before node) i g) false = _
    rw [hOrder,hJob]
    exact (R.originalCCZReplayBlock A.layout B.originalJobs j).auxNodeOriginalOrder_eq_tape gates reports
      A.layout.keyDigits hSlots node i g
  have hm : W.member W.root = member j := witnessMember_root R member j node B p
  change W.selected b ↔ _
  unfold OriginalCCZNodeRealization.selected
  rw [hm]
  change (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (W.order i)) ↔ _
  simp only [ho]
  rfl

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
