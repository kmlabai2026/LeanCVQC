import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestFamilyReadout

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 11200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}

/-- The actual branch uses the recorded physical pad on every
currently occupied original resource packet. -/
structure OriginalCCZBoundaryOnPad
    (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
    (W : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v))
    (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)) : Prop where
  jobs : R.jobs = W.run.jobs
  selected : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past →
    W.member (R.originalCCZRootIndexEquiv W.run jobs j) n = member j n
  pad : ∀ a : R.originalCCZForestSlots lam C past member,
    W.physicalPad fresh (R.originalCCZForestSlotTransport W.run jobs a.val) = p a

namespace OriginalCCZBoundaryOnPad

variable {R : NativeCCZRun v depth ambient} {member : Roots R → CCZPublicMembers depth}
variable {W : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks}
variable {p : R.originalCCZForestSlots lam C past member → Pad (Positions v)}
variable {fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)}

theorem liveKey (h : OriginalCCZBoundaryOnPad R member W p fresh)
    (j : Roots R) (a : MagicSource depth) (ha : a ∈ cczLiveSources (R.originalCCZTreePrefix past j)) (r : Fin 3) :
    W.keys (R.originalCCZRootIndexEquiv W.run h.jobs j) a r =
      p ⟨.inl (j,a.packet (member j) r),Or.inl ⟨a,ha,r,rfl⟩⟩ := by
  let e := R.originalCCZRootIndexEquiv W.run h.jobs
  let slot : R.originalCCZForestSlots lam C past member := ⟨.inl (j,a.packet (member j) r),Or.inl ⟨a,ha,r,rfl⟩⟩
  have hPad : W.physicalPad fresh (.inl (e j,a.packet (member j) r)) = p slot := h.pad slot
  have hLoc : a.packet (W.member (e j)) r = a.packet (member j) r := by
    cases a with
    | inl l => rfl
    | inr n =>
      have hn := (R.mem_originalCCZTreePrefix past j n).1 (mem_cczLiveSources.mp ha).1
      exact congrArg (fun m => Sum.inr (n,CCZNodeAuxPacket.retained m r)) (h.selected j n hn)
  have hHere : a ∈ cczLiveSources (W.run.originalCCZTreePrefix past (e j)) := ha
  have hLive := W.physicalPad_live fresh (e j) a hHere r
  exact hLive.symm.trans ((congrArg (fun s => W.physicalPad fresh (.inl (e j,s))) hLoc).trans hPad)

theorem suppliedKey (h : OriginalCCZBoundaryOnPad R member W p fresh)
    (j : Roots R) (n : CCZTreeNode depth) (hn : past ≤ (R.literalForestNodeEquiv (j,n)).val) (a : CCZNodeAuxPacket) :
    (W.run.originalCCZReplayBlock W.layout W.jobs (R.originalCCZRootIndexEquiv W.run h.jobs j)).originalPacketPad
      (.inr (n,a)) W.layout.keyDigits =
      p ⟨.inl (j,.inr (n,a)),Or.inr ⟨n,(R.mem_originalCCZTreeRest_iff past j n).2 hn,a,rfl⟩⟩ := by
  let e := R.originalCCZRootIndexEquiv W.run h.jobs
  let slot : R.originalCCZForestSlots lam C past member :=
    ⟨.inl (j,.inr (n,a)),Or.inr ⟨n,(R.mem_originalCCZTreeRest_iff past j n).2 hn,a,rfl⟩⟩
  have hPad : W.physicalPad fresh (.inl (e j,.inr (n,a))) = p slot := h.pad slot
  have hRank := R.literalForestNodeEquiv_of_jobs W.run h.jobs j n
  exact (W.physicalPad_aux fresh (e j) n (hRank.symm ▸ hn) a).symm.trans hPad

theorem freshKey (h : OriginalCCZBoundaryOnPad R member W p fresh) (a : TargetOriginalFreshPacket lam C) :
    fresh a = p ⟨.inr a,trivial⟩ := h.pad ⟨.inr a,trivial⟩

end OriginalCCZBoundaryOnPad

namespace OriginalCCZPhysicalBoundaryFamily

variable {R : NativeCCZRun v depth ambient} {member : Roots R → CCZPublicMembers depth}
variable (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)

theorem onPad (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) :
    OriginalCCZBoundaryOnPad R member (L.witness p) p (L.fresh p) :=
  ⟨L.originalJobs.trans (L.witness p).jobs.symm,L.selected p,L.pad p⟩

/-- The original continuation of any single admitted branch agrees
with the family representative for its exact retained pad table. -/
theorem agreement_with_actual
    {p : R.originalCCZForestSlots lam C past member → Pad (Positions v)} (hPast : past ≤ R.nodes)
    {B : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks}
    {fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)}
    (hB : OriginalCCZBoundaryOnPad R member B p fresh) (geom : (L.witness p).run.SuffixGeometryOn B.run (past*Rounds)) :
    let A := L.witness p
    let old (j : Roots A.run) := cczStateMembers (j.val*cczDistillationNodes depth) A.seed.verifierState
    A.run.OriginalBoundaryAgreement B.run past (A.run.boundaryPadSlots past old) A.seed B.seed := by
  intro A old
  let e := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm)
  let f := R.originalCCZRootIndexEquiv B.run hB.jobs
  have hn : R.nodes = A.run.nodes :=
    congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes depth) (L.originalJobs.trans A.jobs.symm)
  have hRoot (j : Roots R) : geom.otherRoot (e j) = f j := Fin.ext rfl
  refine geom.boundaryAgreement_of_frontiers A.layout B.layout A.jobs B.jobs A.roster B.roster
    A.member B.member A.keys B.keys A.seed B.seed (hn ▸ hPast) A.frontier B.frontier ?_ ?_ ?_
  · intro j n hj
    obtain ⟨i,rfl⟩ := e.surjective j
    have hRank := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) i n
    exact (L.selected p i n (hRank ▸ hj)).trans
      ((hB.selected i n (hRank ▸ hj)).symm.trans (congrArg (fun j => B.member j n) (hRoot i).symm))
  · intro j a ha
    obtain ⟨i,rfl⟩ := e.surjective j
    have hLive : a ∈ cczLiveSources (R.originalCCZTreePrefix past i) := ha
    funext r
    exact (L.liveKey_of_pad R member p i a hLive r).trans ((hB.liveKey i a hLive r).symm.trans
      (congrArg (fun j => B.keys j a r) (hRoot i).symm))
  · intro j n hj a
    obtain ⟨i,rfl⟩ := e.surjective j
    have hRank := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) i n
    exact (L.suppliedKey_of_pad R member p i n (hRank ▸ hj) a).trans
      ((hB.suppliedKey i n (hRank ▸ hj) a).symm.trans
        (congrArg (fun j => (B.run.originalCCZReplayBlock B.layout B.jobs j).originalPacketPad (.inr (n,a)) B.layout.keyDigits)
          (hRoot i).symm))

end OriginalCCZPhysicalBoundaryFamily

end QSampVerif.TriorthogonalCCZ
