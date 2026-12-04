import Theorems.Lem_QSampVerif_CCZNativeTreePreparedAux

set_option autoImplicit false
set_option maxRecDepth 5750
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation GardenHose PauliBinary
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v))
variable (R : HonestPlacedNodeReplay (v:=v) node member split tr π)

def nativeControlledRootPadChart (K : CCZNodeAuxPacket → Pad (Positions v)) : Prop :=
  ∀ i g, let aux := literalUseReplayAux split tr π (R.pads i) (R.decoded i)
    controlledResourceReindex split tr (packetData (aux.left g) (aux.right g) ∘ Subtype.val) (aux.output g) =
      K ∘ controlledUseResourceAddress node member i g

private theorem controlledResource_basis_actual (i : Fin 14) (g : Fin 3) (x : Qubits ambient) :
    controlledResourceReindex split tr
      (fun j => P.auxPacketBasis node x (controlledUseResourceAddress node member i g (nativeControlledResourceRole split tr j)))
      (fun r => P.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((member node i g,false,(tr r).1,(tr r).2),1))) =
    P.auxPacketBasis node x ∘ controlledUseResourceAddress node member i g := by
  let e := controlledResourceEndpointEquiv split tr
  funext j
  obtain ⟨a,rfl⟩ := e.surjective j
  unfold controlledResourceReindex e
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases a with s | r
  · have h := (controlledResourceEndpointEquiv_apply split tr (.inl s)).trans (nativeControlledResourceRole_eq split tr s)
    exact congrArg (P.auxPacketBasis node x ∘ controlledUseResourceAddress node member i g) (Sum.inr.inj h).symm
  · have h := (controlledResourceEndpointEquiv_apply split tr (.inr r)).trans (controlledEndpointEquiv_output split tr r)
    simp only [Sum.elim_inr,Sum.inr.inj h,controlledUseResourceAddress]

/-- Indexed ciphertext of one post-four-ary, terminally decorated
controlled member, on its actual location in the original paired job. -/
noncomputable def placedDecoratedMember (K : CCZNodeAuxPacket → Pad (Positions v))
    (i : Fin 14) (g : Fin 3) (label order : Bool) (x : Qubits ambient) : ℂ :=
  indexedCipherColumn π (fun e : GadgetMemberEndpoint 2 => K (CCZNodeAuxPacket.gadget i g ((label,e.1),e.2)))
    (decoratedRoutedMember (xor label order) 0 1)
    (fun e => P.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((label,e.1),e.2)))

noncomputable def placedLowerZeroPackets (K : CCZNodeAuxPacket → Pad (Positions v))
    (i : Fin 14) (g : Fin 3) (x : Qubits ambient) : ℂ :=
  ∏ s : Fin 2, cipherBasis v π (K (CCZNodeAuxPacket.lower i g s)) false
    (P.auxPacketBasis node x (CCZNodeAuxPacket.lower i g s))

/-- The two original lower packets are independently encoded zero columns. -/
theorem indexed_lowerZeros (p : RegisterKeys v 2) (a : RegisterBasis v 2) :
    indexedCipherColumn π p (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)) a =
      ∏ s : Fin 2, cipherBasis v π (p s) false (a s) := by
  have hz (b : Qubits 2) : (bitsEquiv 2).symm b = 0 ↔ b = fun _ => false := by
    constructor
    · intro h
      exact (bitsEquiv 2).symm.injective (h.trans rfl)
    · rintro rfl
      rfl
  unfold indexedCipherColumn cnotLowerTrack
  simp only [hz,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The fresh use kernel is exactly one originally ordered authenticated
decorated member times the two original independent zero packets. -/
theorem placedControlledAux_postFour (K : CCZNodeAuxPacket → Pad (Positions v))
    (h : nativeControlledRootPadChart node member split tr π R K)
    (i : Fin 14) (g : Fin 3) (x : Qubits ambient) :
    P.placedControlledAux node member split tr π R i g x =
      P.placedDecoratedMember node π K i g (member node i g) (R.order i g) x *
      P.placedLowerZeroPackets node π K i g x := by
  unfold placedControlledAux
  dsimp only
  rw [controlledResourceCipher_selected_member]
  rw [h i g,P.controlledResource_basis_actual node member split tr i g x]
  let acting := member node i g
  let chosen := useDecodedBit (R.decoded i).2.2 g
  have hRoute : xor acting (R.order i g) = chosen := by
    have hAct := congrFun (R.member_eq i) g
    change acting = xor chosen (R.order i g) at hAct
    rw [hAct]
    cases chosen <;> cases R.order i g <;> rfl
  let p := fun e : GadgetMemberEndpoint 2 => K (CCZNodeAuxPacket.gadget i g ((acting,e.1),e.2))
  let a := fun e : GadgetMemberEndpoint 2 => P.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((acting,e.1),e.2))
  let q := fun s : Fin 2 => K (CCZNodeAuxPacket.lower i g s)
  let b := fun s : Fin 2 => P.auxPacketBasis node x (CCZNodeAuxPacket.lower i g s)
  change wordGadgetMemberPad (nativeGadgetMemberBasis π (fun j => (p j).x))
    (nativeGadgetMemberBasis π (fun j => (p j).z)) (gadgetMemberPhysicalAmplitudes chosen false ∘ memberTerminalCnot 0 1)
    (nativeGadgetMemberBasis π a) *
    indexedCipherColumn π q (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)) b =
    indexedCipherColumn π p (decoratedRoutedMember (xor acting (R.order i g)) 0 1) a *
      (∏ s, cipherBasis v π (q s) false (b s))
  rw [hRoute,indexedCipherColumn_decoratedRoutedMember chosen 0 1 (by decide),indexed_lowerZeros]

private theorem bool_pair_product {A : Type*} [CommMonoid A] (f : Bool → A) (b : Bool) :
    f b * f (!b) = ∏ s, f s := by
  rw [Fintype.prod_bool]
  cases b <;> simp [mul_comm]

/-- The physical original bank contains both ordered decorated members.
Regardless of the verifier's chosen member, its other state is the
independent unopened product from the same original auxiliary jobs. -/
theorem preparedNodeFresh_all_original_jobs (K : CCZNodeAuxPacket → Pad (Positions v))
    (hBasic : PostFourBasicPads node member split tr π R K)
    (hCtrl : nativeControlledRootPadChart node member split tr π R K)
    (hInactive : ∀ i x, R.inactive i (P.placedInactiveAux node member i x) =
      ∏ g : Fin 3, P.placedDecoratedMember node π K i g (!(member node i g)) (R.order i g) x)
    (x : Qubits ambient) :
    P.honestPlacedNodeFresh node member split tr π R x =
      P.postFourOuter node π K x * P.postFourSyndrome node π K x * P.postFourHadamards node π K x *
      ∏ i : Fin 14, ∏ g : Fin 3, (∏ m : Bool, P.placedDecoratedMember node π K i g m (R.order i g) x) *
        P.placedLowerZeroPackets node π K i g x := by
  rw [P.honestPlacedNodeFresh_postFour node member split tr π R K hBasic]
  apply congrArg (fun z : ℂ => P.postFourOuter node π K x * P.postFourSyndrome node π K x * P.postFourHadamards node π K x * z)
  apply Finset.prod_congr rfl
  intro i _
  rw [hInactive i x,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [P.placedControlledAux_postFour node member split tr π R K hCtrl i g x]
  conv_lhs => rw [mul_right_comm]
  exact congrArg (fun z : ℂ => z * P.placedLowerZeroPackets node π K i g x)
    (bool_pair_product (fun m => P.placedDecoratedMember node π K i g m (R.order i g) x) (member node i g))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
