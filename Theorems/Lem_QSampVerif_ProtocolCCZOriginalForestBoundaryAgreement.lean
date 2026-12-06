import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPadFibre
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlFrontier

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)

private abbrev Pads := R.originalCCZForestSlots lam C past member → Pad (Positions v)

/-- The value of a retained live key is read from the same canonical
physical pad table in every actual verifier realization. -/
theorem liveKey_of_pad (p : Pads (past := past) (lam := lam) (C := C) R member)
    (j : Roots R) (a : MagicSource depth) (ha : a ∈ cczLiveSources (R.originalCCZTreePrefix past j)) (r : Fin 3) :
    let A := L.witness p
    let e := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm)
    A.keys (e j) a r = p ⟨.inl (j,a.packet (member j) r),Or.inl ⟨a,ha,r,rfl⟩⟩ := by
  intro A e
  let slot : R.originalCCZForestSlots lam C past member := ⟨.inl (j,a.packet (member j) r),Or.inl ⟨a,ha,r,rfl⟩⟩
  have hPad : A.physicalPad (L.fresh p) (.inl (e j,a.packet (member j) r)) = p slot := L.pad p slot
  have hLoc : a.packet (A.member (e j)) r = a.packet (member j) r := by
    cases a with
    | inl l => rfl
    | inr n =>
      have hn := (R.mem_originalCCZTreePrefix past j n).1 (mem_cczLiveSources.mp ha).1
      exact congrArg (fun m => Sum.inr (n,CCZNodeAuxPacket.retained m r)) (L.selected p j n hn)
  have hHere : a ∈ cczLiveSources (A.run.originalCCZTreePrefix past (e j)) := ha
  have hLive := A.physicalPad_live (L.fresh p) (e j) a hHere r
  exact hLive.symm.trans ((congrArg (fun s => A.physicalPad (L.fresh p) (.inl (e j,s))) hLoc).trans hPad)

/-- Every unopened original resource key is likewise determined at
its own actual physical address by the same uniform pad table. -/
theorem suppliedKey_of_pad (p : Pads (past := past) (lam := lam) (C := C) R member)
    (j : Roots R) (n : CCZTreeNode depth) (hn : past ≤ (R.literalForestNodeEquiv (j,n)).val) (a : CCZNodeAuxPacket) :
    let A := L.witness p
    let e := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm)
    (A.run.originalCCZReplayBlock A.layout A.jobs (e j)).originalPacketPad (.inr (n,a)) A.layout.keyDigits =
      p ⟨.inl (j,.inr (n,a)),Or.inr ⟨n,(R.mem_originalCCZTreeRest_iff past j n).2 hn,a,rfl⟩⟩ := by
  intro A e
  let slot : R.originalCCZForestSlots lam C past member :=
    ⟨.inl (j,.inr (n,a)),Or.inr ⟨n,(R.mem_originalCCZTreeRest_iff past j n).2 hn,a,rfl⟩⟩
  have hPad : A.physicalPad (L.fresh p) (.inl (e j,.inr (n,a))) = p slot := L.pad p slot
  have hRank := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) j n
  exact (A.physicalPad_aux (L.fresh p) (e j) n (hRank.symm ▸ hn) a).symm.trans hPad

theorem freshKey_of_pad (p : Pads (past := past) (lam := lam) (C := C) R member)
    (a : TargetOriginalFreshPacket lam C) :
    L.fresh p a = p ⟨.inr a,trivial⟩ := L.pad p ⟨.inr a,trivial⟩

/-- The actual admitted successors for a common physical pad table
have agreeing live keys and disclosed controls, even when they use
different original consumed refinements. -/
theorem boundaryAgreement (M : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)
    (p : Pads (past := past) (lam := lam) (C := C) R member) (hPast : past ≤ R.nodes)
    (geom : (L.witness p).run.SuffixGeometryOn (M.witness p).run (past*Rounds)) :
    let A := L.witness p
    let B := M.witness p
    let old (j : Roots A.run) := cczStateMembers (j.val*cczDistillationNodes depth) A.seed.verifierState
    A.run.OriginalBoundaryAgreement B.run past (A.run.boundaryPadSlots past old) A.seed B.seed := by
  intro A B old
  let e := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm)
  let f := R.originalCCZRootIndexEquiv B.run (M.originalJobs.trans B.jobs.symm)
  have hn : R.nodes = A.run.nodes :=
    congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes depth) (L.originalJobs.trans A.jobs.symm)
  have hRoot (j : Roots R) : geom.otherRoot (e j) = f j := Fin.ext rfl
  refine geom.boundaryAgreement_of_frontiers A.layout B.layout A.jobs B.jobs A.roster B.roster
    A.member B.member A.keys B.keys A.seed B.seed (hn ▸ hPast) A.frontier B.frontier ?_ ?_ ?_
  · intro j n hj
    obtain ⟨i,rfl⟩ := e.surjective j
    have hRank := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) i n
    exact (L.selected p i n (hRank ▸ hj)).trans
      ((M.selected p i n (hRank ▸ hj)).symm.trans (congrArg (fun j => B.member j n) (hRoot i).symm))
  · intro j a ha
    obtain ⟨i,rfl⟩ := e.surjective j
    have hLive : a ∈ cczLiveSources (R.originalCCZTreePrefix past i) := ha
    funext r
    exact (L.liveKey_of_pad R member p i a hLive r).trans ((M.liveKey_of_pad R member p i a hLive r).symm.trans
      (congrArg (fun j => B.keys j a r) (hRoot i).symm))
  · intro j n hj a
    obtain ⟨i,rfl⟩ := e.surjective j
    have hRank := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) i n
    exact (L.suppliedKey_of_pad R member p i n (hRank ▸ hj) a).trans
      ((M.suppliedKey_of_pad R member p i n (hRank ▸ hj) a).symm.trans
        (congrArg (fun j => (B.run.originalCCZReplayBlock B.layout B.jobs j).originalPacketPad (.inr (n,a)) B.layout.keyDigits)
          (hRoot i).symm))

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
