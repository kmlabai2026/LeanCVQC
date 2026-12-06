import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestReplayLayout

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str} {P : Prover}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {R : NativeCCZRun v depth ambient} {member : Roots R → CCZPublicMembers depth}

private abbrev Slots := R.originalCCZForestSlots lam C past member
private abbrev Pads := Slots (R := R) (C := C) (lam := lam) (past := past) (member := member) → Pad (Positions v)

/-- Extend a pad table on the exact occupied physical slots so it can be
read by the forest ket. The extension is ignored at every unused slot. -/
noncomputable def occupiedPadValue (p : Pads (R := R) (C := C) (lam := lam) (past := past) (member := member))
    (a : R.OriginalCCZForestSlot lam C) : Pad (Positions v) :=
  if h : a ∈ R.originalCCZForestSlots lam C past member then p ⟨a,h⟩ else ⟨0,0⟩

@[simp]
theorem occupiedPadValue_at (p : Pads (R := R) (C := C) (lam := lam) (past := past) (member := member))
    (a : Slots (R := R) (C := C) (lam := lam) (past := past) (member := member)) :
    occupiedPadValue p a.val = p a := dif_pos a.property

variable (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)
variable (h : L.HasGeometry)

include h in
/-- All original witnesses use one physical root placement in the common ledger. -/
theorem replayBlock_place_eq
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (p : Pads (R := R) (lam := lam) (C := C) (past := past) (member := member)) (j : Roots R) :
    (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs j).place = (R.rootAt j).layout.place := by
  let W := L.witness p
  let e := R.originalCCZRootIndexEquiv W.run (L.originalJobs.trans W.jobs.symm)
  have hSame := R.originalCCZReplayBlock_sameLayout W.run W.layout L.originalJobs W.jobs (h p) gates reports hSlots j
  have hNative : (W.run.originalCCZReplayBlock W.layout W.jobs (e j)).place = (W.run.rootAt (e j)).layout.place :=
    (W.run.originalCCZReplayBlock W.layout W.jobs (e j)).place_eq_of_roster (W.run.rootAt (e j)).layout
      ((W.layout.originalCCZBlock_roster (W.jobs.symm.trans (W.run.rootAt (e j)).jobsEq)).trans
        (W.roster.trans (W.run.rootAt (e j)).rosterEq.symm))
  exact hSame.1.trans (hNative.trans ((h p).place j.val j.isLt (e j).isLt).symm)

include h in
/-- The actual unopened future preparations read their own original
physical pad coordinates, in the common root ledger of a pad family. -/
theorem replayBlock_recordedAux
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (p : Pads (R := R) (lam := lam) (C := C) (past := past) (member := member)) (j : Roots R)
    (node : CCZTreeNode depth) (hFuture : node ∈ R.originalCCZTreeRest past j) (a : CCZNodeAuxPacket) :
    (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs j).originalPacketPad (.inr (node,a))
      (L.witness p).layout.keyDigits =
    occupiedPadValue p (.inl (j,.inr (node,a))) := by
  let W := L.witness p
  let e := R.originalCCZRootIndexEquiv W.run (L.originalJobs.trans W.jobs.symm)
  have hSame := R.originalCCZReplayBlock_sameLayout W.run W.layout L.originalJobs W.jobs (h p) gates reports hSlots j
  have hRank := R.literalForestNodeEquiv_of_jobs W.run (L.originalJobs.trans W.jobs.symm) j node
  have hFuture' : past ≤ (W.run.literalForestNodeEquiv (e j,node)).val := hRank ▸ (R.mem_originalCCZTreeRest_iff past j node).1 hFuture
  let b : Slots (R := R) (C := C) (lam := lam) (past := past) (member := member) :=
    ⟨.inl (j,.inr (node,a)),Or.inr ⟨node,hFuture,a,rfl⟩⟩
  have hWord : W.physicalPad (L.fresh p) (.inl (e j,.inr (node,a))) = p b := L.pad p b
  exact (hSame.2.1 (.inr (node,a))).trans
    ((W.physicalPad_aux (L.fresh p) (e j) node hFuture' a).symm.trans
      (hWord.trans (occupiedPadValue_at p b).symm))

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
