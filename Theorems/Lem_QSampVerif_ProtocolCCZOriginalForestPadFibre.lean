import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadFibre
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSlotTransport

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 10600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}

/-- The all-pads original prefix: vary only the original private tape in
each cell, and use one chart for the actual physical occupied packets. -/
structure OriginalCCZPhysicalBoundaryFamily
    (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth) (past : ℕ)
    (V : ClassicalVerifier) (x : Str) (start gates reports : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) where
  originalJobs : R.jobs = protocolPreparationJobs lam C
  witness : (R.originalCCZForestSlots lam C past member → Pad (Positions v)) →
    OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks
  fresh : (R.originalCCZForestSlots lam C past member → Pad (Positions v)) →
    TargetOriginalFreshPacket lam C → Pad (Positions v)
  selected : ∀ p j n, (R.literalForestNodeEquiv (j,n)).val < past →
    (witness p).member (R.originalCCZRootIndexEquiv (witness p).run (originalJobs.trans (witness p).jobs.symm) j) n = member j n
  pad : ∀ p (a : R.originalCCZForestSlots lam C past member),
    (witness p).physicalPad (fresh p) (R.originalCCZForestSlotTransport (witness p).run
      (originalJobs.trans (witness p).jobs.symm) a.val) = p a

namespace OriginalCCZPhysicalBoundaryFamily

noncomputable section

variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (j : Roots R) (node : CCZTreeNode depth)

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val

variable (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)

private abbrev OldPads := R.originalCCZForestSlots lam C (rank R j node) member → Pad (Positions v)

private theorem witnessJobs (p : OldPads (lam := lam) (C := C) R member j node) :
    R.jobs = (L.witness p).run.jobs := L.originalJobs.trans (L.witness p).jobs.symm

private def witnessRoot (p : OldPads (lam := lam) (C := C) R member j node) :
    Roots (L.witness p).run :=
  R.originalCCZRootIndexEquiv (L.witness p).run (witnessJobs R member j node L p) j

private def witnessMember (p : OldPads (lam := lam) (C := C) R member j node) :
    Roots (L.witness p).run → CCZPublicMembers depth :=
  member ∘ (R.originalCCZRootIndexEquiv (L.witness p).run (witnessJobs R member j node L p)).symm

theorem witnessMember_root (p : OldPads (lam := lam) (C := C) R member j node) :
    witnessMember R member j node L p (witnessRoot R member j node L p) = member j :=
  congrArg member ((R.originalCCZRootIndexEquiv (L.witness p).run (witnessJobs R member j node L p)).symm_apply_apply j)

/-- Each private realization has a genuine local native path at the
same original ledger clock and with the chosen newly disclosed members. -/
noncomputable def onNode (p : OldPads (lam := lam) (C := C) R member j node)
    (raw : Path P (start+rank R j node*cczDistillationNodeRounds) cczDistillationNodeRounds) :
    OriginalCCZNodeRealization v depth ambient lam C P V x start gates reports split tracks := by
  let w := L.witness p
  let h := witnessJobs R member j node L p
  let e := R.originalCCZRootIndexEquiv w.run h
  have hRank : (w.run.literalForestNodeEquiv (e j,node)).val = rank R j node :=
    R.literalForestNodeEquiv_of_jobs w.run h j node
  apply w.onNode P (e j) node hRank (witnessMember R member j node L p) _ raw
  intro i n hi
  have ht := R.literalForestNodeEquiv_of_jobs w.run h (e.symm i) n
  rw [e.apply_symm_apply] at ht
  have hs := L.selected p (e.symm i) n (ht ▸ hi)
  change w.member (e (e.symm i)) n = member (e.symm i) n at hs
  rw [e.apply_symm_apply] at hs
  exact hs

private theorem onNode_oldKeys (p : OldPads (lam := lam) (C := C) R member j node)
    (raw : Path P (start+rank R j node*cczDistillationNodeRounds) cczDistillationNodeRounds) :
    let W := onNode R member j node L p raw
    let A := L.witness p
    let e := R.originalCCZRootIndexEquiv A.run (witnessJobs R member j node L p)
    let K (a : CCZNodeAuxPacket) := (A.run.originalCCZReplayBlock A.layout A.jobs (e j)).originalPacketPad
      (.inr (node,a)) A.layout.keyDigits
    let child (i : Fin 14) := A.keys (e j) (node.childSource i)
    W.oldKeys = ((originalNodeKeyTapeEquiv node (member j) tracks) (K,child)).1 := by
  intro W A e K child
  have hMem : W.member W.root = member j := witnessMember_root R member j node L p
  unfold OriginalCCZNodeRealization.oldKeys
  rw [hMem]
  rfl

private theorem onNode_oldPad (p : OldPads (lam := lam) (C := C) R member j node)
    (raw : Path P (start+rank R j node*cczDistillationNodeRounds) cczDistillationNodeRounds) :
    let W := onNode R member j node L p raw
    ∀ a : W.run.OriginalCCZForestSlot lam C,
      (match a with
        | .inl (i,r) => (W.run.originalCCZReplayBlock W.layout W.jobs i).liveTreePad W.layout.keyDigits W.seed r
        | .inr r => L.fresh p r) =
      (L.witness p).physicalPad (L.fresh p) a := by
  intro W a
  rcases a with ⟨i,r⟩|r <;> rfl

attribute [local irreducible] NativeCCZRun.originalCCZForestCutPadEquiv originalNodeKeyTapeEquiv

/-- Both halves of the original node pad table are read at the
physical current node, retaining all unopened pads as well. -/
theorem onNode_padPair (p : OldPads (lam := lam) (C := C) R member j node)
    (raw : Path P (start+rank R j node*cczDistillationNodeRounds) cczDistillationNodeRounds) :
    let A := L.witness p
    let e := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm)
    let K (a : CCZNodeAuxPacket) := (A.run.originalCCZReplayBlock A.layout A.jobs (e j)).originalPacketPad
      (.inr (node,a)) A.layout.keyDigits
    let child (i : Fin 14) := A.keys (e j) (node.childSource i)
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let N := originalNodeKeyTapeEquiv (v := v) node (member j) tracks
    N.symm (E p).1 = (K,child) := by
  let W := onNode R member j node L p raw
  let A := L.witness p
  let h := witnessJobs R member j node L p
  let e := R.originalCCZRootIndexEquiv A.run h
  let K (a : CCZNodeAuxPacket) := (A.run.originalCCZReplayBlock A.layout A.jobs (e j)).originalPacketPad
    (.inr (node,a)) A.layout.keyDigits
  let child (i : Fin 14) := A.keys (e j) (node.childSource i)
  let S := R.originalCCZForestSlots lam C (rank R j node) member
  let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
  let N := originalNodeKeyTapeEquiv (v := v) node (member j) tracks
  have hMem : W.member W.root = member j := witnessMember_root R member j node L p
  obtain ⟨hAux,hChild,_⟩ := R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks p
  have hP (a : S) := L.pad p a
  have hK : (N.symm (E p).1).1 = K := by
    funext a
    let aa : S := ⟨.inl (j,.inr (node,a)),R.originalCCZForestSlots_containsNode lam C member j node
      ⟨_,Or.inl ⟨a,rfl⟩,rfl⟩⟩
    have hRead : A.physicalPad (L.fresh p) (.inl (e j,.inr (node,a))) = p aa := hP aa
    have hFresh : A.physicalPad (L.fresh p) (.inl (e j,.inr (node,a))) = K a :=
      A.physicalPad_aux (L.fresh p) (e j) node (R.literalForestNodeEquiv_of_jobs A.run h j node).ge a
    trans p aa
    · exact hAux a
    · exact hRead.symm.trans hFresh
  have hChildren : (N.symm (E p).1).2 = child := by
    funext i r
    let bb : S := ⟨.inl (j,node.childPacket (member j) i r),R.originalCCZForestSlots_containsNode lam C member j node
      ⟨_,Or.inr ⟨(i,r),rfl⟩,rfl⟩⟩
    have hRead : A.physicalPad (L.fresh p) (.inl (e j,node.childPacket (member j) i r)) = p bb := hP bb
    have hLive : node.childSource i ∈ cczLiveSources (A.run.originalCCZTreePrefix
        (A.run.literalForestNodeEquiv (e j,node)).val (e j)) := by
      exact cczLiveSources_contains_children (A.run.originalCCZTreePrefix_next node (j := e j)).1
        (CCZTreeNode.mem_childSources.mpr ⟨i,rfl⟩)
    have hKey := W.frontier.livePads W.root (node.childSource i) hLive r
    rw [hMem,node.childSource_packet (member j) i r] at hKey
    have hKey' : A.physicalPad (L.fresh p) (.inl (e j,node.childPacket (member j) i r)) = child i r := hKey
    trans p bb
    · exact hChild i r
    · exact hRead.symm.trans hKey'
  exact Prod.ext hK hChildren

/-- The opened local key read by each genuine verifier state is the
opened part of the fixed physical pad split. -/
theorem onNode_opened (p : OldPads (lam := lam) (C := C) R member j node)
    (raw : Path P (start+rank R j node*cczDistillationNodeRounds) cczDistillationNodeRounds) :
    (onNode R member j node L p raw).oldKeys =
      (R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks p).1.1 := by
  have hp := onNode_padPair R member j node L p raw
  have hw := onNode_oldKeys R member j node L p raw
  dsimp only at hp hw
  rw [← hp,Equiv.apply_symm_apply] at hw
  exact hw

/-- A physical successor family still uses an actual original verifier
and the exact new raw extension of one original predecessor tape. -/
def ReplaysNode (after : OriginalCCZPhysicalBoundaryFamily R member (rank R j node+1)
      V x start gates reports split tracks lam C)
    (raw : Path P (start+rank R j node*cczDistillationNodeRounds) cczDistillationNodeRounds) : Prop :=
  ∀ p, ∃ old : OldPads (lam := lam) (C := C) R member j node,
    let W := onNode R member j node L old raw
    (after.witness p).run = W.run ∧
    (after.witness p).layout = W.layout ∧
    (after.witness p).tape = W.tape ∧
    (after.witness p).prior = W.nextTranscript ∧
    after.fresh p = L.fresh old

set_option maxRecDepth 18000 in
/-- Every retained physical pad table admits a next original verifier
state on the same raw node path whenever one strict clear refinement
is compatible with the disclosed node choice. -/
theorem next (raw : Path P (start+rank R j node*cczDistillationNodeRounds) cczDistillationNodeRounds)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n) (b : Labels)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) (r : Lower v) (i : Inactive v)
    (unused : OriginalNodeUnopenedKeys v)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (onNode R member j node L p raw).run.π = π)
    (hFields : ∀ p, (onNode R member j node L p raw).publicFields = F)
    (hPick : ∀ p, (onNode R member j node L p raw).selected b)
    (hAdmit : ∀ l,
      let key := (originalNodeRetainedTapeEquiv π split tracks b.1 b.2).symm (q,s,d,r,i,l)
      originalNodeTapeGuards π split tracks (V.msgBound x) F key.1 key.2.1 key.2.2 b) :
    ∃ after : OriginalCCZPhysicalBoundaryFamily R member (rank R j node+1) V x start gates reports split tracks lam C,
      ReplaysNode R member j node L after raw := by
  let k := rank R j node
  let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
  let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
  let S := R.originalCCZForestSlots lam C k member
  let T := R.originalCCZForestSlots lam C (k+1) member
  let live (p : T → Pad (Positions v)) := (D p).1
  let outside (p : T → Pad (Positions v)) := (D p).2
  let key (p : T → Pad (Positions v)) := (originalNodeRetainedTapeEquiv π split tracks b.1 b.2).symm (q,s,d,r,i,live p)
  let old (p : T → Pad (Positions v)) := E.symm ((key p,unused),outside p)
  let W (p : T → Pad (Positions v)) := onNode R member j node L (old p) raw
  have hBook (p : T → Pad (Positions v)) : (W p).oldKeys = key p := by
    have hE : E (old p) = ((key p,unused),outside p) := E.apply_symm_apply _
    exact (onNode_opened R member j node L (old p) raw).trans (congrArg (Prod.fst ∘ Prod.fst) hE)
  have hKey (p : T → Pad (Positions v)) : (W p).oldKeys =
      (originalNodeRetainedTapeEquiv (W p).run.π split tracks b.1 b.2).symm (q,s,d,r,i,live p) := by
    rw [hCode (old p)]
    exact hBook p
  have hG (p : T → Pad (Positions v)) : originalNodeTapeGuards (W p).run.π split tracks (V.msgBound x)
      (W p).publicFields (W p).oldKeys.1 (W p).oldKeys.2.1 (W p).oldKeys.2.2 b := by
    have hπ : (W p).run.π = π := hCode (old p)
    have hF : (W p).publicFields = F := hFields (old p)
    rw [hπ,hF,hBook p]
    exact hAdmit (live p)
  let data (p : T → Pad (Positions v)) :=
    (W p).next_of_retainedTape b q s d r i (live p) hUse hSyn hBell (hPick (old p)) (hKey p) (hG p)
  let last (p : T → Pad (Positions v)) := (data p).choose
  let nextState (p : T → Pad (Positions v)) := (W p).toNextBoundary (last p) (live p)
    (data p).choose_spec.1 (data p).choose_spec.2.2.2
  let hJT (p : T → Pad (Positions v)) := witnessJobs R member j node L (old p)
  have hRank (p : T → Pad (Positions v)) : ((W p).run.literalForestNodeEquiv ((W p).root,(W p).node)).val = k :=
    R.literalForestNodeEquiv_of_jobs (W p).run (hJT p) j node
  let nxt (p : T → Pad (Positions v)) : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports
      (k+1) split tracks := congrArg (·+1) (hRank p) ▸ nextState p
  have hSame (p : T → Pad (Positions v)) :
      (nxt p).run = (W p).run ∧ HEq (nxt p).member (W p).member ∧ HEq (nxt p).physicalPad (nextState p).physicalPad := by
    let W' := nextState p
    have h : (nxt p).run = W'.run ∧ HEq (nxt p).member W'.member ∧ HEq (nxt p).physicalPad W'.physicalPad := by
      generalize congrArg (·+1) (hRank p) = η
      cases η
      exact ⟨rfl,HEq.rfl,HEq.rfl⟩
    exact h
  refine ⟨⟨L.originalJobs,nxt,fun p => L.fresh (old p),?_,?_⟩,?_⟩
  · intro p a n _
    let A := L.witness (old p)
    let e := R.originalCCZRootIndexEquiv A.run (hJT p)
    have hh := (hSame p).1
    have hm := (hSame p).2.1
    have he : (nxt p).member (R.originalCCZRootIndexEquiv (nxt p).run (L.originalJobs.trans (nxt p).jobs.symm) a) n =
        (W p).member (e a) n := by
      cases hh
      exact congrArg (fun f => f (e a) n) (eq_of_heq hm)
    change _ = member a n
    exact he.trans (congrArg (fun z => member z n) (e.symm_apply_apply a))
  · intro p a
    let A := L.witness (old p)
    let e := R.originalCCZRootIndexEquiv A.run (hJT p)
    let t := R.originalCCZForestSlotTransport (lam := lam) (C := C) A.run (hJT p)
    have hh := (hSame p).1
    have hp := (hSame p).2.2
    have he : (nxt p).physicalPad (L.fresh (old p))
        (R.originalCCZForestSlotTransport (nxt p).run (L.originalJobs.trans (nxt p).jobs.symm) a.val) =
        (nextState p).physicalPad (L.fresh (old p)) (t a.val) := by
      cases hh
      exact congrArg (fun f => f (L.fresh (old p)) (t a.val)) (eq_of_heq hp)
    refine he.trans ?_
    obtain ⟨hOut,hLive⟩ := (W p).nextBoundary_physicalPad (last p) (live p)
      (data p).choose_spec.1 (data p).choose_spec.2.2.2 (L.fresh (old p))
    have hScope : a.val ∈ R.originalCCZForestParentSlots lam C j node (member j) ∪ J := by
      rw [← R.originalCCZForestSlots_next lam C member j node]
      exact a.property
    rcases hScope with ⟨u,hu⟩|ha
    · have hSlot : a.val = .inl (j,node.retainedPacket (member j) u) := hu.symm
      have hm : (W p).member (W p).root = member j := witnessMember_root R member j node L (old p)
      have hSlot' : t a.val = .inl ((W p).root,(W p).node.retainedPacket ((W p).member (W p).root) u) :=
        (congrArg t hSlot).trans (congrArg (fun m => Sum.inl ((W p).root,(W p).node.retainedPacket m u)) hm.symm)
      have hParent : (nextState p).physicalPad (L.fresh (old p)) (t a.val) = live p u := by
        exact (congrArg ((nextState p).physicalPad (L.fresh (old p))) hSlot').trans (hLive u)
      have hKey' := R.originalCCZForestNextPadEquiv_parent (lam := lam) (C := C) member j node u p
      exact hParent.trans (hKey'.trans (congrArg p (Subtype.ext hSlot.symm)))
    · let ao : J := ⟨a.val,ha⟩
      have hOutMem := (R.originalCCZForestSlotTransport_outsideMem A.run (hJT p) member j node a.val).2 ha
      have hM : (W p).member (W p).root = member j := witnessMember_root R member j node L (old p)
      have hOutMem' : t a.val ∈ (W p).run.OriginalCCZForestOutside (lam := lam) (C := C) (W p).member (W p).root (W p).node := by
        refine ⟨hOutMem.1,?_⟩
        intro hh
        have hEq := congrArg ((W p).run.originalCCZForestNodeSlots lam C (W p).root (W p).node) hM
        exact hOutMem.2 (hEq ▸ hh)
      let a' : S := ⟨a.val,ha.1⟩
      have hOld : A.physicalPad (L.fresh (old p)) (t a.val) = old p a' := L.pad (old p) a'
      have hRead := (R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks (old p)).2.2 ao
      have hE : E (old p) = ((key p,unused),outside p) := E.apply_symm_apply _
      change (E (old p)).2 ao = old p a' at hRead
      rw [hE] at hRead
      have hAfter := R.originalCCZForestNextPadEquiv_outside (lam := lam) (C := C) member j node p ao
      exact (hOut ⟨t a.val,hOutMem'⟩).trans
        ((onNode_oldPad R member j node L (old p) raw _).trans
          (hOld.trans (hRead.symm.trans (hAfter.trans (congrArg p (Subtype.ext rfl))))))
  · intro p
    refine ⟨old p,?_⟩
    have h : (nxt p).run = (nextState p).run ∧ (nxt p).layout = (nextState p).layout ∧
        (nxt p).tape = (nextState p).tape ∧ (nxt p).prior = (nextState p).prior := by
      generalize congrArg (·+1) (hRank p) = η
      cases η
      exact ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,rfl⟩

end

end OriginalCCZPhysicalBoundaryFamily

end QSampVerif.TriorthogonalCCZ
