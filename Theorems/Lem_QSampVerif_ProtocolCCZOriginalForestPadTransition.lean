import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestCutPads

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 9100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

attribute [local irreducible] originalNodeKeyTapeEquiv originalCCZForestCutPadEquiv

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun v depth ambient)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Members := R.Roots → CCZPublicMembers depth
private abbrev Slot := R.OriginalCCZForestSlot lam C

/-- Extend the pad table for the currently occupied packet coordinates
to the common forest slot domain used by the physical state. -/
noncomputable def originalCCZForestPadTable (S : Set (R.Slot (lam := lam) (C := C)))
    (p : S → Pad (Positions v)) : R.Slot (lam := lam) (C := C) → Pad (Positions v) :=
  fun a => if ha : a ∈ S then p ⟨a,ha⟩ else ⟨0,0⟩

theorem originalCCZForestPadTable_apply (S : Set (R.Slot (lam := lam) (C := C)))
    (p : S → Pad (Positions v)) (a : S) : R.originalCCZForestPadTable S p a = p a := by
  exact dif_pos a.2

/-- Local input and output pad abstractions retain exactly the same
unopened outside table, together with the actual new three-packet key. -/
theorem originalCCZForestPadTable_transition (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth)
    (tracks : Fin 4 ≃ Bool × Fin 2) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let S := R.originalCCZForestSlots lam C k member
    let J := S \ R.originalCCZForestNodeSlots lam C j node (member j)
    let T := R.originalCCZForestSlots lam C (k+1) member
    let ein := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let eout := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    ∀ localKeys : OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v, ∀ outside : J → Pad (Positions v),
    ∀ live : RegisterKeys v 3,
      let old := R.originalCCZForestPadTable S (ein.symm (localKeys,outside))
      let new := R.originalCCZForestPadTable T (eout.symm (live,outside))
      (∀ p ∈ J, new p = old p) ∧
      (∀ r, new (.inl (j,node.retainedPacket (member j) r)) = live r) ∧
      ((originalNodeKeyTapeEquiv node (member j) tracks).symm localKeys).1 = (fun a => old (.inl (j,.inr (node,a)))) ∧
      ((originalNodeKeyTapeEquiv node (member j) tracks).symm localKeys).2 =
        (fun i r => old (.inl (j,(node.childSource i).packet (member j) r))) := by
  intro k S J T ein eout localKeys outside live old new
  let a := ein.symm (localKeys,outside)
  let b := eout.symm (live,outside)
  have ha : ein a = (localKeys,outside) := ein.apply_symm_apply _
  have hb : eout b = (live,outside) := eout.apply_symm_apply _
  obtain ⟨hAux,hChild,hOldOutside⟩ := R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks a
  change ∀ p : J, (ein a).2 p = a ⟨p.val,p.2.1⟩ at hOldOutside
  have hwhole : T = R.originalCCZForestParentSlots lam C j node (member j) ∪ J :=
    R.originalCCZForestSlots_next lam C member j node
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    let u : J := ⟨p,hp⟩
    let u' : T := ⟨p,hwhole.symm ▸ Or.inr hp⟩
    have hA := hOldOutside u
    have hB := R.originalCCZForestNextPadEquiv_outside (lam := lam) (C := C) member j node b u
    change (eout b).2 u = b u' at hB
    rw [ha] at hA
    rw [hb] at hB
    exact (R.originalCCZForestPadTable_apply T b u').trans (hB.symm.trans
      (hA.trans (R.originalCCZForestPadTable_apply S a ⟨p,hp.1⟩).symm))
  · intro r
    let u : T := ⟨.inl (j,node.retainedPacket (member j) r),hwhole.symm ▸ Or.inl ⟨r,rfl⟩⟩
    have h := R.originalCCZForestNextPadEquiv_parent (lam := lam) (C := C) member j node r b
    change (eout b).1 r = b u at h
    rw [hb] at h
    exact (R.originalCCZForestPadTable_apply T b u).trans h.symm
  · funext p
    let u : S := ⟨.inl (j,.inr (node,p)),R.originalCCZForestSlots_containsNode lam C member j node ⟨_,Or.inl ⟨p,rfl⟩,rfl⟩⟩
    have h := hAux p
    change ((originalNodeKeyTapeEquiv node (member j) tracks).symm (ein a).1).1 p = a u at h
    rw [ha] at h
    exact h.trans (R.originalCCZForestPadTable_apply S a u).symm
  · funext i r
    let u : S := ⟨.inl (j,node.childPacket (member j) i r),
      R.originalCCZForestSlots_containsNode lam C member j node ⟨_,Or.inr ⟨(i,r),rfl⟩,rfl⟩⟩
    have h := hChild i r
    change ((originalNodeKeyTapeEquiv node (member j) tracks).symm (ein a).1).2 i r = a u at h
    rw [ha] at h
    rw [CCZTreeNode.childSource_packet]
    exact h.trans (R.originalCCZForestPadTable_apply S a u).symm

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
