import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryRealization
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPadTransition

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)

/-- Effective pad coordinates of the actual admitted original controller,
with the untouched target preparation keyed by its actual fresh table. -/
noncomputable def physicalPad (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)) :
    w.run.OriginalCCZForestSlot lam C → Pad (Positions v)
  | .inl (j,a) => (w.run.originalCCZReplayBlock w.layout w.jobs j).liveTreePad w.layout.keyDigits w.seed a
  | .inr a => fresh a

theorem physicalPad_aux (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v))
    (j : Roots w.run) (node : CCZTreeNode depth)
    (h : past ≤ (w.run.literalForestNodeEquiv (j,node)).val) (a : CCZNodeAuxPacket) :
    w.physicalPad fresh (.inl (j,.inr (node,a))) =
      (w.run.originalCCZReplayBlock w.layout w.jobs j).originalPacketPad (.inr (node,a)) w.layout.keyDigits :=
  w.frontier.freshPads j node h a

theorem physicalPad_live (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v))
    (j : Roots w.run) (a : MagicSource depth) (h : a ∈ cczLiveSources (w.run.originalCCZTreePrefix past j)) (r : Fin 3) :
    w.physicalPad fresh (.inl (j,a.packet (w.member j) r)) = w.keys j a r :=
  w.frontier.livePads j a h r

attribute [local irreducible] physicalPad originalNodeKeyTapeEquiv NativeCCZRun.originalCCZForestCutPadEquiv

/-- The opened component of the exact uniform current physical pad
split is the actual controller's original opened-key book. -/
theorem physicalPad_opened
    (j : Roots w.run) (node : CCZTreeNode depth) (hPast : (w.run.literalForestNodeEquiv (j,node)).val = past)
    (member : Roots w.run → CCZPublicMembers depth)
    (hMember : ∀ j n, (w.run.literalForestNodeEquiv (j,n)).val < past → w.member j n = member j n)
    (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)) :
    let E := w.run.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let K := fun a => (w.run.originalCCZReplayBlock w.layout w.jobs j).originalPacketPad (.inr (node,a)) w.layout.keyDigits
    let child := fun i => w.keys j (node.childSource i)
    (E (fun a => w.physicalPad fresh a)).1.1 = ((originalNodeKeyTapeEquiv node (member j) tracks) (K,child)).1 := by
  intro E K child
  let k := (w.run.literalForestNodeEquiv (j,node)).val
  let S := w.run.originalCCZForestSlots lam C k member
  let p (a : S) := w.physicalPad fresh a
  let L := originalNodeKeyTapeEquiv (v := v) node (member j) tracks
  change (E p).1.1 = (L (K,child)).1
  obtain ⟨ha,hc,_⟩ := w.run.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks p
  have hPrev : past ≤ (w.run.literalForestNodeEquiv (j,node)).val := hPast.ge
  have hFresh (a : CCZNodeAuxPacket) : w.physicalPad fresh (.inl (j,.inr (node,a))) = K a :=
    w.physicalPad_aux fresh j node hPrev a
  have hK : (L.symm (E p).1).1 = K := by
    funext a
    let u : S := ⟨.inl (j,.inr (node,a)),w.run.originalCCZForestSlots_containsNode lam C member j node
      ⟨_,Or.inl ⟨a,rfl⟩,rfl⟩⟩
    have h := ha a
    change (L.symm (E p).1).1 a = p u at h
    trans w.physicalPad fresh (.inl (j,.inr (node,a)))
    · exact h
    · exact hFresh a
  have hClock : k = past := hPast
  have hMember' (a : Roots w.run) (n : CCZTreeNode depth) (hn : (w.run.literalForestNodeEquiv (a,n)).val < k) :
      w.member a n = member a n := by
    rw [hClock] at hn
    exact hMember a n hn
  have hOld : w.run.OriginalCCZForestFrontier w.layout w.jobs w.member w.keys k w.seed := by
    rw [hClock]
    exact w.frontier
  have hFrontier := w.run.originalCCZForestFrontier_of_pastMembers w.layout w.jobs k w.member member
    hMember' w.keys w.seed hOld
  have hChild : (L.symm (E p).1).2 = child := by
    funext i r
    have hLive := cczLiveSources_contains_children (w.run.originalCCZTreePrefix_next node (j := j)).1
      (CCZTreeNode.mem_childSources.mpr ⟨i,rfl⟩)
    have hShown : node.childSource i ∈ cczLiveSources (w.run.originalCCZTreePrefix k j) := hLive
    have hPad : w.physicalPad fresh (.inl (j,(node.childSource i).packet (member j) r)) = child i r := by
      rw [physicalPad]
      exact hFrontier.livePads j (node.childSource i) hShown r
    rw [node.childSource_packet (member j) i r] at hPad
    let u : S := ⟨.inl (j,node.childPacket (member j) i r),w.run.originalCCZForestSlots_containsNode lam C member j node
      ⟨_,Or.inr ⟨(i,r),rfl⟩,rfl⟩⟩
    have h := hc i r
    change (L.symm (E p).1).2 i r = p u at h
    exact h.trans hPad
  have hLK : L.symm (E p).1 = (K,child) := Prod.ext hK hChild
  have he := congrArg L hLK
  rw [L.apply_symm_apply] at he
  exact congrArg Prod.fst he

attribute [local semireducible] originalNodeKeyTapeEquiv in
theorem physicalPad_onNode_opened (P : Prover)
    (j : Roots w.run) (node : CCZTreeNode depth) (hPast : (w.run.literalForestNodeEquiv (j,node)).val = past)
    (member : Roots w.run → CCZPublicMembers depth)
    (hMember : ∀ j n, (w.run.literalForestNodeEquiv (j,n)).val < past → w.member j n = member j n)
    (raw : Path P (start+past*Rounds) Rounds) (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)) :
    let W := w.onNode P j node hPast member hMember raw
    let E := w.run.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    (E (fun a => w.physicalPad fresh a)).1.1 = W.oldKeys :=
  w.physicalPad_opened j node hPast member hMember fresh

end QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization
