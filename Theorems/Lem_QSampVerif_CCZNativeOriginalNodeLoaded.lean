import Theorems.Lem_QSampVerif_ProtocolTargetCCZLoadedInputChart
import Theorems.Lem_QSampVerif_CCZNativeNodeMassChart
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeOperator

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

private abbrev Inactive (v : ℕ) := Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tr 0 10

private noncomputable def originalCCZLocalLoadedSlots (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) :
    (UseBankPacket → Report v) ≃ (RegisterBasis v 6 × Tail v split tr) × Inactive v := by
  let E := Equiv.arrowCongr targetCCZLocalBank (Equiv.refl (Report v))
  let H := (Equiv.prodUnique (Fin 6 ⊕ TargetCCZAuxPacket → Report v) Unit).symm
  let L := targetCCZLoadedInputEquiv v split tr selected Unit
  let R : NativeUseRegister v split tr 0 (Inactive v × Unit) ≃
      (RegisterBasis v 6 × Tail v split tr) × Inactive v :=
    ⟨fun x => ((x.1,x.2.1),x.2.2.2.1),
      fun x => (x.1.1,x.1.2,fun j => j.elim0,x.2,()),
      fun x => by
        obtain ⟨a,b,z,i,⟨⟩⟩ := x
        have hz : z = (fun j : Fin 0 => j.elim0) := funext fun j => j.elim0
        rw [hz]
        rfl,
      fun _ => rfl⟩
  exact E.trans (H.trans (L.trans R))

private theorem originalCCZLocalLoadedSlots_working (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (a : UseBankPacket → Report v) (r : Fin 6) :
    (originalCCZLocalLoadedSlots v split tr selected a).1.1 r = a (.inl r) := rfl

private theorem originalCCZLocalLoadedSlots_inactive (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (a : UseBankPacket → Report v)
    (g : Fin 3) (r : GadgetMemberEndpoint 2) :
    (originalCCZLocalLoadedSlots v split tr selected a).2 g r = a (terminalInactiveSlot selected (g,r)) := by
  change (targetCCZLoadedAuxEquiv v split tr selected
    (fun t => a (targetCCZLocalBank.symm (.inr t)))).2 g r = _
  rw [targetCCZLoadedAuxEquiv_inactive]
  rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Outside the fourteen original opened invocation registers, carry
the unopened members and all unopened syndrome, decoder and outside
physical packets in their original separate coordinates. -/
abbrev OriginalNodeLoadedReference :=
  (Fin 14 → Inactive v) × ((NodePostUseFresh → Report v) × AmbientPacketReference (P.fullBankPlace node member))

/-- The literal original prepared global bank after the outer encoder,
before the first of its 140 injection replies. -/
noncomputable def originalNodeLoadedInputBasis
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Qubits ambient ≃ NativeUseLayerRegister v split tr 0 (P.OriginalNodeLoadedReference node member) := by
  let E := P.fullNodeBankBasis node member
  let a := ((Equiv.sumArrowEquivProdArrow (Fin 14 × UseBankPacket) NodePostUseFresh (Report v)).trans
    ((Equiv.curry _ _ _).prodCongr (Equiv.refl _))).prodCongr
      (Equiv.refl (AmbientPacketReference (P.fullBankPlace node member)))
  let b := Equiv.prodAssoc (Fin 14 → UseBankPacket → Report v) (NodePostUseFresh → Report v)
    (AmbientPacketReference (P.fullBankPlace node member))
  let c := (Equiv.piCongrRight (fun i : Fin 14 => originalCCZLocalLoadedSlots v split tr (member node i))).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)
  let d := Equiv.prodAssoc (Fin 14 → RegisterBasis v 6 × Tail v split tr) (Fin 14 → Inactive v)
    ((NodePostUseFresh → Report v) × AmbientPacketReference (P.fullBankPlace node member))
  exact E.trans (a.trans (b.trans ((c.prodCongr (Equiv.refl _)).trans (d.trans
    (nativeUseLayerInitialEquiv v split tr _).symm))))

theorem originalNodeLoadedInputBasis_working
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient)
    (i : Fin 14) (r : Fin 6) (p : Positions v) :
    let a := P.originalNodeLoadedInputBasis node member split tr x
    ((nativeUseLayerInitialEquiv v split tr _ a).1 i).1 r p =
      packetBit (x (P.place (node.useInputPacket member i r,finProdFinEquiv p))) := by
  intro a
  let F := P.fullNodeBankBasis node member x
  let Z := originalCCZLocalLoadedSlots v split tr (member node i)
  have hAux : ((nativeUseLayerInitialEquiv v split tr _ a).1 i).1 =
      (Z (fun k => F.1 (.inl (i,k)))).1.1 := by
    change (((nativeUseLayerInitialEquiv v split tr _) ((nativeUseLayerInitialEquiv v split tr _).symm _)).1 i).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hAux,originalCCZLocalLoadedSlots_working,P.fullNodeBankBasis_at]
  rfl

/-- At entry, the loaded resource tail reads exactly the originally
selected public H and controlled-CNOT packet bank. -/
theorem originalNodeLoadedInputBasis_aux
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) (i : Fin 14) :
    let a := P.originalNodeLoadedInputBasis node member split tr x
    let F := P.fullNodeBankBasis node member x
    ((nativeUseLayerInitialEquiv v split tr _ a).1 i).2 =
      (targetCCZLoadedAuxEquiv v split tr (member node i)
        (fun k => F.1 (.inl (i,targetCCZLocalBank.symm (.inr k))))).1 := by
  intro a F
  let L := nativeUseLayerInitialEquiv v split tr (P.OriginalNodeLoadedReference node member)
  change ((L (L.symm _)).1 i).2 = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The node keeps the unopened original alternatives and prefetched
later Clifford resources in its external chart at entry. -/
theorem originalNodeLoadedInputBasis_inactive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : Qubits ambient) (i : Fin 14) (g : Fin 3) (r : GadgetMemberEndpoint 2) :
    let a := P.originalNodeLoadedInputBasis node member split tr x
    let F := P.fullNodeBankBasis node member x
    a.2.1 i g r = F.1 (.inl (i,terminalInactiveSlot (member node i) (g,r))) := by
  intro a F
  let L := nativeUseLayerInitialEquiv v split tr (P.OriginalNodeLoadedReference node member)
  change (L a).2.1 i g r = _
  change (L (L.symm _)).2.1 i g r = _
  rw [Equiv.apply_symm_apply]
  exact originalCCZLocalLoadedSlots_inactive v split tr (member node i) (fun k => F.1 (.inl (i,k))) g r

theorem originalNodeLoadedInputBasis_fresh
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) (j : NodePostUseFresh) :
    let a := P.originalNodeLoadedInputBasis node member split tr x
    a.2.2.1 j = (P.fullNodeBankBasis node member x).1 (.inr j) := by
  intro a
  let L := nativeUseLayerInitialEquiv v split tr (P.OriginalNodeLoadedReference node member)
  change (L a).2.2.1 j = _
  change (L (L.symm _)).2.2.1 j = _
  rw [Equiv.apply_symm_apply]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
