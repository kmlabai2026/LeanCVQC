import Theorems.Lem_QSampVerif_CCZNativeTreeNodeFactor

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2550000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZTreeNode

variable {depth : ℕ}

theorem useInputPacket_magic (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (r : Fin 3) :
    node.useInputPacket member i (Fin.castAdd 3 r) = node.childPacket member i r := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match e.symm (e (.inl r)) with
    | .inl t => node.childPacket member i t
    | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t i)) = _
  rw [Equiv.symm_apply_apply]

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v))
variable (R : HonestPlacedNodeReplay (v:=v) node member split tr π)

def childInitialKeys (i : Fin 14) : RegisterKeys v 3 :=
  nativeUseBoundaryWorkingKeys split tr π (R.pads i) (R.decoded i) 0 ∘ Fin.castAdd 3

noncomputable def childInitialColumn (i : Fin 14) : QState ambient := fun x =>
  authenticatedMagicColumn π (childInitialKeys node member split tr π R i)
    (fun r => P.decoderPacketReport x (node.childPacket member i r))

private noncomputable def invocationFresh (i : Fin 14) (x : Qubits ambient) : ℂ :=
  let chosen := useDecodedBit (R.decoded i).2.2
  let a := (ambientPacketBasis (P.useBankPlace node member i) x).1 ∘ nativeUseMemberPerm (R.order i)
  let keys := literalUseReplayAux split tr π (R.pads i) (R.decoded i)
  literalLocalUseResourceTail split tr chosen i π keys 0 a * R.inactive i (literalUseInactiveBankBasis chosen a)

private theorem orderedCCZResourceColumn_child (i : Fin 14) (x : Qubits ambient) :
    orderedCCZResourceColumn split tr i π (R.pads i) (R.decoded i) (R.order i) (R.inactive i)
      (ambientPacketBasis (P.useBankPlace node member i) x).1 =
      P.childInitialColumn node member split tr π R i x * P.invocationFresh node member split tr π R i x := by
  let q := P.useBankPlace node member i
  let a := (ambientPacketBasis q x).1
  have he (r : Fin 3) : (a ∘ nativeUseMemberPerm (R.order i)) (useBankPacketIndex (.inl (r.castAdd 3))) =
      P.decoderPacketReport x (node.childPacket member i r) := by
    rw [Function.comp_apply,nativeUseMemberPerm_packet]
    change a (useBankPacketIndex (.inl (r.castAdd 3))) = _
    funext p
    unfold a
    rw [ambientPacketBasis_used,P.useBankPlace_packet]
    change packetBit (x (P.place (node.useInputPacket member i (r.castAdd 3),finProdFinEquiv p))) = _
    rw [node.useInputPacket_magic member i r]
    rfl
  have hReport : (fun r : Fin 3 => (a ∘ nativeUseMemberPerm (R.order i)) (useBankPacketIndex (.inl (r.castAdd 3)))) =
    fun r => P.decoderPacketReport x (node.childPacket member i r) := funext he
  unfold orderedCCZResourceColumn logicalCCZResourceColumn
  dsimp only
  change encodeRegister v 3 π (childInitialKeys node member split tr π R i)
    (fun y (_ : Unit) => (magicState (y 0,y 1,y 2) : ℂ)) _ () * P.invocationFresh node member split tr π R i x = _
  rw [hReport]
  rfl

/-- Independently prepared node-local resources, excluding the fourteen
original or recursively retained magic input columns. -/
noncomputable def honestPlacedNodeFresh : QState ambient := fun x =>
  let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
  let initial := encodeRegister v 42 π R.initialKeys
    (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
    (ambientPacketBasis q x).1 ()
  let fresh := ∏ i, P.invocationFresh node member split tr π R i x
  initial * fresh * P.nodeUnopenedResourceColumn node member π R.syndromeKeys R.decoderKeys (fun _ => 1) x

/-- Split the concrete native input into its fourteen live magic columns,
its unopened node-local resource bank, and untouched ambient complement. -/
theorem honestPlacedNodeInput_factors (η : P.HonestOutsideNode node member → ℂ) (x : Qubits ambient) :
    P.honestPlacedNodeInput node member split tr π R η x =
      (∏ i, P.childInitialColumn node member split tr π R i x) *
      (P.honestPlacedNodeFresh node member split tr π R x * η (P.outsideNodeWord node member x)) := by
  unfold honestPlacedNodeInput honestOrderedNodeResources useBankProduct
  dsimp only
  simp_rw [P.orderedCCZResourceColumn_child node member split tr π R]
  rw [Finset.prod_mul_distrib]
  unfold honestPlacedNodeFresh nodeUnopenedResourceColumn
  simp only [Function.comp_apply,nodeSpectatorOutside_word,mul_one]
  ac_rfl

/-- Opening a different subtree or using this node's earlier child column
cannot change any of these originally independent resources. -/
theorem honestPlacedNodeFresh_owned_congr {x y : Qubits ambient}
    (h : ∀ (a : CCZNodeAuxPacket) (p : Fin (3*7^v)), x (P.place (.inr (node,a),p)) = y (P.place (.inr (node,a),p))) :
    P.honestPlacedNodeFresh node member split tr π R x = P.honestPlacedNodeFresh node member split tr π R y := by
  let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
  have hEncoder : (ambientPacketBasis q x).1 = (ambientPacketBasis q y).1 := by
    funext r p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    exact congrArg packetBit (h _ _)
  have hInv (i : Fin 14) : P.invocationFresh node member split tr π R i x = P.invocationFresh node member split tr π R i y := by
    let a := (ambientPacketBasis (P.useBankPlace node member i) x).1 ∘ nativeUseMemberPerm (R.order i)
    let b := (ambientPacketBasis (P.useBankPlace node member i) y).1 ∘ nativeUseMemberPerm (R.order i)
    have hAux (t : UseBankAux) : a (useBankPacketIndex (.inr t)) = b (useBankPacketIndex (.inr t)) := by
      unfold a b
      simp only [Function.comp_apply,nativeUseMemberPerm_packet]
      rcases t with ⟨g,s⟩ | (⟨g,⟨⟨c,l,k,j⟩,s⟩⟩ | ⟨g,r⟩) <;> {
        funext p
        simp only [ambientPacketBasis_used,P.useBankPlace_packet]
        exact congrArg packetBit (h _ _) }
    have hInactive : literalUseInactiveBankBasis (useDecodedBit (R.decoded i).2.2) a =
        literalUseInactiveBankBasis (useDecodedBit (R.decoded i).2.2) b := by
      funext g e
      exact hAux _
    have hTail := literalLocalUseResourceTail_support split tr (useDecodedBit (R.decoded i).2.2) i π
      (literalUseReplayAux split tr π (R.pads i) (R.decoded i)) 0 a b hAux
    unfold invocationFresh
    change _ * R.inactive i (literalUseInactiveBankBasis _ a) = _ * R.inactive i (literalUseInactiveBankBasis _ b)
    rw [hTail,hInactive]
  have hPost (f : NodePostUseFresh) :
      P.decoderPacketReport x (.inr (node,nodePostUseFreshPacket f)) =
      P.decoderPacketReport y (.inr (node,nodePostUseFreshPacket f)) := by
    funext p
    exact congrArg packetBit (h _ _)
  have hS := P.placedSyndromeFreshColumn_postUseFresh_congr node member π R.syndromeKeys hPost
  have hD := P.decoderFutureAmplitude_postUseFresh_congr node π R.decoderKeys hPost
  unfold honestPlacedNodeFresh nodeUnopenedResourceColumn
  simp only
  rw [hEncoder,hS,hD]
  exact congrArg (fun z : ℂ => _ * z * (_ * _ * 1)) (Finset.prod_congr rfl (fun i _ => hInv i))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
