import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeCovariance
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestBoundaryAgreement

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {R : NativeCCZRun v depth ambient} {member : Roots R → CCZPublicMembers depth}

/-- A family can vary its original pad records while preserving the
actual geometry and the order bits read by the remaining protocol. -/
def HasGeometry (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C) :=
  ∀ p, R.SuffixGeometryOn (L.witness p).run (past*Rounds)

theorem ReplaysNode.hasGeometry {j : Roots R} {node : CCZTreeNode depth}
    {L : OriginalCCZPhysicalBoundaryFamily R member (R.literalForestNodeEquiv (j,node)).val
      V x start gates reports split tracks lam C}
    {T : OriginalCCZPhysicalBoundaryFamily R member ((R.literalForestNodeEquiv (j,node)).val+1)
      V x start gates reports split tracks lam C}
    {raw : Path P (start+(R.literalForestNodeEquiv (j,node)).val*Rounds) Rounds}
    (h : ReplaysNode R member j node L T raw) (g : L.HasGeometry) : T.HasGeometry := by
  intro p
  obtain ⟨old,he,_,_,_⟩ := h p
  have hp := g old
  rw [he]
  exact hp.mono (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem ReplaysNode.sameOrder {j : Roots R} {node : CCZTreeNode depth}
    {L : OriginalCCZPhysicalBoundaryFamily R member (R.literalForestNodeEquiv (j,node)).val
      V x start gates reports split tracks lam C}
    {T : OriginalCCZPhysicalBoundaryFamily R member ((R.literalForestNodeEquiv (j,node)).val+1)
      V x start gates reports split tracks lam C}
    {raw : Path P (start+(R.literalForestNodeEquiv (j,node)).val*Rounds) Rounds}
    (h : ReplaysNode R member j node L T raw) (g : ∀ p, (L.witness p).run.orders = R.orders) :
    ∀ p, (T.witness p).run.orders = R.orders := by
  intro p
  obtain ⟨old,he,_,_,_⟩ := h p
  rw [he]
  exact g old

/-- The actual original fields of a selected node are common across
its physical pad realizations. -/
theorem onNode_fields_of_geometry {j : Roots R} {node : CCZTreeNode depth}
    (L : OriginalCCZPhysicalBoundaryFamily R member (R.literalForestNodeEquiv (j,node)).val
      V x start gates reports split tracks lam C)
    (raw : Path P (start+(R.literalForestNodeEquiv (j,node)).val*Rounds) Rounds) (h : L.HasGeometry)
    (p q : R.originalCCZForestSlots lam C (R.literalForestNodeEquiv (j,node)).val member → Pad (Positions v)) :
    (onNode R member j node L p raw).publicFields = (onNode R member j node L q raw).publicFields := by
  let A := L.witness p
  let B := L.witness q
  let a := onNode R member j node L p raw
  let b := onNode R member j node L q raw
  let e := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm)
  let f := R.originalCCZRootIndexEquiv B.run (L.originalJobs.trans B.jobs.symm)
  have hRankA := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) j node
  have hRankB := R.literalForestNodeEquiv_of_jobs B.run (L.originalJobs.trans B.jobs.symm) j node
  have hLen : (A.run.rootAt (e j)).before.length = (B.run.rootAt (f j)).before.length :=
    ((h p).otherRoot_beforeLength j).symm.trans ((h q).otherRoot_beforeLength j)
  have hRoot (W : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports
      (R.literalForestNodeEquiv (j,node)).val split tracks) (i : Roots W.run) :
      (W.run.originalCCZReplayBlock W.layout W.jobs i).place = (W.run.rootAt i).layout.place :=
    (W.run.originalCCZReplayBlock W.layout W.jobs i).place_eq_of_roster (W.run.rootAt i).layout
      ((W.layout.originalCCZBlock_roster (W.jobs.symm.trans (W.run.rootAt i).jobsEq)).trans (W.roster.trans (W.run.rootAt i).rosterEq.symm))
  have hPlace : a.nativeLayout.place = b.nativeLayout.place := (hRoot A (e j)).trans
    (((h p).place j.val j.isLt (e j).isLt).symm.trans (((h q).place j.val j.isLt (f j).isLt).trans (hRoot B (f j)).symm))
  have hMember : a.member a.root = b.member b.root :=
    (witnessMember_root R member j node L p).trans (witnessMember_root R member j node L q).symm
  have hClock : a.clock = b.clock :=
    congrArg (fun k => start+k*Rounds) (hRankA.trans hRankB.symm)
  have hAC : HEq a.raw raw := eqRec_heq (φ := fun k => Path P (start+k*Rounds) Rounds) hRankA.symm raw
  have hBC : HEq b.raw raw := eqRec_heq (φ := fun k => Path P (start+k*Rounds) Rounds) hRankB.symm raw
  exact a.publicFields_eq_of_geometry b hLen hPlace rfl hMember hClock (hAC.trans hBC.symm)

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
