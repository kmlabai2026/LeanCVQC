import Theorems.Lem_QSampVerif_CCZNativePreparedAuxProduct
import Theorems.Lem_QSampVerif_CCZNativeOriginalPlacedLoadedResources
import Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderJointInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeSeed

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 15300

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := L.OriginalNodeLoadedReference node member

/-- The original unopened alternatives and the prefetched syndrome
and decoder packets share the loaded node's exact external register. -/
def originalNodePreparedPassiveColumn (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool) (r : L.Ref node member) : ℂ :=
  ((∏ j : Fin 3, ∏ c : Fin 3,
    encrypt π (K (CCZNodeAuxPacket.checkX j c)) (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false))
      (r.2.1 (.inl (j,c))) ()) *
    (∏ j : Fin 3, ∏ c : Fin 9,
      cipherBasis v π (K (CCZNodeAuxPacket.checkZ j c)) false (r.2.1 (.inr (.inl (j,c)))))) *
    (∏ g : Fin 11,
      encryptedHadamardResource v π (K (CCZNodeAuxPacket.decoderH g 0)) (K (CCZNodeAuxPacket.decoderH g 1))
        (r.2.1 (.inr (.inr (g,0)))) (r.2.1 (.inr (.inr (g,1))))) *
    ∏ i : Fin 14, originalNodeInactive node member π K order i (r.1 i)

/-- The original fresh outer-encoder block is the corresponding
prefix of the normalized selected Four auxiliaries. -/
theorem originalNodeEncoderColumn_postFour (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (x : Qubits ambient) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) L.place
    encodeRegister v 42 π (originalNodeOuterKeys K)
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis place x).1 () = L.postFourOuter node π K x := by
  intro place
  rw [initializeThreeOuterBlocks_cipher_product]
  unfold postFourOuter
  apply Finset.prod_congr rfl
  intro j _
  let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
  have h : (ambientPacketBasis place x).1 j = L.auxPacketBasis node x (CCZNodeAuxPacket.outer a.1 a.2) := by
    funext p
    rw [ambientPacketBasis_used]
    rfl
  rw [h]
  rfl

private theorem originalNodePreparedPassiveColumn_at (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient) :
    let z := nativeUseLayerInitialEquiv v split tr _ (L.originalNodeLoadedInputBasis node member split tr x)
    L.originalNodePreparedPassiveColumn node member π K order z.2 =
      L.postFourSyndrome node π K x *
        (∏ g : Fin 11,
          encryptedHadamardResource v π (K (CCZNodeAuxPacket.decoderH g 0)) (K (CCZNodeAuxPacket.decoderH g 1))
            (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 0))
            (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 1))) *
          ∏ i : Fin 14, ∏ g : Fin 3, L.placedDecoratedMember node π K i g (!(member node i g)) (order i g) x := by
  intro z
  have hFresh (j : NodePostUseFresh) :
      z.2.2.1 j = L.auxPacketBasis node x (nodePostUseFreshPacket j) := by
    have h : z.2.2.1 j = (L.fullNodeBankBasis node member x).1 (.inr j) :=
      L.originalNodeLoadedInputBasis_fresh node member split tr x j
    refine h.trans ?_
    funext t
    rw [L.fullNodeBankBasis_at]
    rfl
  have hInactive (i : Fin 14) (g : Fin 3) (e : GadgetMemberEndpoint 2) :
      z.2.1 i g e = L.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((!(member node i g),e.1),e.2)) := by
    have h : z.2.1 i g e = (L.fullNodeBankBasis node member x).1 (.inl (i,terminalInactiveSlot (member node i) (g,e))) :=
      L.originalNodeLoadedInputBasis_inactive node member split tr x i g e
    refine h.trans ?_
    funext t
    rw [L.fullNodeBankBasis_at]
    rfl
  have hAt (i : Fin 14) : originalNodeInactive node member π K order i (z.2.1 i) =
      ∏ g : Fin 3, L.placedDecoratedMember node π K i g (!(member node i g)) (order i g) x := by
    unfold originalNodeInactive placedDecoratedMember
    refine Finset.prod_congr rfl fun g _ => ?_
    let m := !(member node i g)
    let keys (e : GadgetMemberEndpoint 2) := K (CCZNodeAuxPacket.gadget i g ((m,e.1),e.2))
    let amp : (GadgetMemberEndpoint 2 → Report v) → ℂ :=
      indexedCipherColumn π keys (decoratedRoutedMember (xor m (order i g)) 0 1)
    exact congrArg amp (funext (hInactive i g))
  unfold originalNodePreparedPassiveColumn postFourSyndrome
  simp only [hFresh,nodePostUseFreshPacket,hAt]

private theorem bool_product_chosen_first {A : Type*} [CommMonoid A] (f : Bool → A) (b : Bool) :
    (∏ c : Bool, f c) = f b * f (!b) := by
  cases b <;> simp [mul_comm]

/-- The physical prepared node tensor at its own packet addresses, with
explicit original auxiliary pads and gadget orders. -/
noncomputable def originalNodePostFourProduct (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (x : Qubits ambient) : ℂ :=
  L.postFourOuter node π K x * L.postFourSyndrome node π K x * L.postFourHadamards node π K x *
    ∏ i : Fin 14, ∏ g : Fin 3, (∏ m : Bool, L.placedDecoratedMember node π K i g m (order i g) x) *
      L.placedLowerZeroPackets node π K i g x

/-- The explicit incoming prepared tensor uses only the actual packet
placement, with no dependence on original consumed key records. -/
theorem originalNodePostFourProduct_eq_of_place {before' after' : List PreparationTreeKind}
    (T : CCZGlobalPreparationLayout v depth ambient before' after') (hPlace : L.place = T.place)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient) :
    L.originalNodePostFourProduct node π K order x = T.originalNodePostFourProduct node π K order x := by
  have hRead (p : CCZNodeAuxPacket) : L.auxPacketBasis node x p = T.auxPacketBasis node x p := by
    unfold auxPacketBasis decoderPacketReport
    rw [hPlace]
  unfold originalNodePostFourProduct postFourOuter postFourSyndrome postFourHadamards placedDecoratedMember
    placedLowerZeroPackets
  simp only [hRead]

/-- Split the prepared node tensor for any explicit original incoming
pad table on the actual physical packet addresses. -/
theorem originalNodePostFourProduct_loadedInput
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord) :
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      let z := nativeUseLayerInitialEquiv v split tr _ (L.originalNodeLoadedInputBasis node member split tr x)
      let place := CCZTreeNode.placePackets (cczEncoderPacket node) L.place
      let outer := encodeRegister v 42 π (originalNodeOuterKeys K)
        (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
        (ambientPacketBasis place x).1 ()
      let fresh (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π
        (originalNodeUsePads node member tr K child i) (b i) 0 10 (z.1 i).2
      L.originalNodePostFourProduct node π K order x =
        outer * (∏ i, fresh i) * L.originalNodePreparedPassiveColumn node member π K order z.2 := by
  intro hMember x z place outer fresh
  let hPair (h : Fin 67) := encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.hadamard h 0)) (K (CCZNodeAuxPacket.hadamard h 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 1))
  let useH (i : Fin 14) := ∏ h : Fin 4, encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.useH i h 0)) (K (CCZNodeAuxPacket.useH i h 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 1))
  let decoderH := ∏ g : Fin 11, encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.decoderH g 0)) (K (CCZNodeAuxPacket.decoderH g 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 1))
  let used (i : Fin 14) := ∏ g : Fin 3, L.placedDecoratedMember node π K i g (member node i g) (order i g) x *
    L.placedLowerZeroPackets node π K i g x
  let passive (i : Fin 14) := ∏ g : Fin 3, L.placedDecoratedMember node π K i g (!(member node i g)) (order i g) x
  have hH : L.postFourHadamards node π K x = (∏ i, useH i) * decoderH := by
    change (∏ h, hPair h) = _
    rw [← Equiv.prod_comp CCZNodeAuxPacket.hadamardRoster hPair,Fintype.prod_sum_type,Fintype.prod_prod_type]
    rfl
  have hUse (i : Fin 14) : fresh i = useH i * used i :=
    L.originalNodeLoadedResourceTail_placed node member split tr π K child b order hMember i x
  have hParts (i : Fin 14) :
      (∏ g : Fin 3, (∏ m : Bool, L.placedDecoratedMember node π K i g m (order i g) x) *
        L.placedLowerZeroPackets node π K i g x) = used i * passive i := by
    unfold used passive
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    rw [bool_product_chosen_first _ (member node i g)]
    ac_rfl
  have hPassive : L.originalNodePreparedPassiveColumn node member π K order z.2 =
      L.postFourSyndrome node π K x * decoderH * ∏ i, passive i :=
    L.originalNodePreparedPassiveColumn_at node member split tr π K order x
  have hOuter : outer = L.postFourOuter node π K x := L.originalNodeEncoderColumn_postFour node π K x
  unfold originalNodePostFourProduct
  rw [hH,hOuter,hPassive]
  simp only [hParts,hUse,Finset.prod_mul_distrib]
  ac_rfl

/-- The actual 271 normalized Four roots of a node form exactly the
original encoder, the opened use resources and the passive amplitude
on the original arbitrary-child input chart. -/
theorem originalNodeFourRoots_loadedInput
    (gates reports : ℕ) (hDigits : ∀ d ∈ L.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord) :
    let K (a : CCZNodeAuxPacket) := L.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v L.π
    let order (i : Fin 14) (g : Fin 3) := L.auxNodeOriginalOrder gates reports hDigits hSlots node i g
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      let z := nativeUseLayerInitialEquiv v split tr _ (L.originalNodeLoadedInputBasis node member split tr x)
      let place := CCZTreeNode.placePackets (cczEncoderPacket node) L.place
      let outer := encodeRegister v 42 π (originalNodeOuterKeys K)
        (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
        (ambientPacketBasis place x).1 ()
      let fresh (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π
        (originalNodeUsePads node member tr K child i) (b i) 0 10 (z.1 i).2
      (∏ a : CCZPreparedAuxJob, L.auxRootColumn gates reports hDigits hSlots node a x) =
        outer * (∏ i, fresh i) * L.originalNodePreparedPassiveColumn node member π K order z.2 := by
  intro K π order hMember x z place outer fresh
  let hPair (h : Fin 67) := encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.hadamard h 0)) (K (CCZNodeAuxPacket.hadamard h 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 1))
  let useH (i : Fin 14) := ∏ h : Fin 4, encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.useH i h 0)) (K (CCZNodeAuxPacket.useH i h 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 1))
  let decoderH := ∏ g : Fin 11, encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.decoderH g 0)) (K (CCZNodeAuxPacket.decoderH g 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 1))
  let used (i : Fin 14) := ∏ g : Fin 3, L.placedDecoratedMember node π K i g (member node i g) (order i g) x *
    L.placedLowerZeroPackets node π K i g x
  let passive (i : Fin 14) := ∏ g : Fin 3, L.placedDecoratedMember node π K i g (!(member node i g)) (order i g) x
  have hH : L.postFourHadamards node π K x = (∏ i, useH i) * decoderH := by
    change (∏ h, hPair h) = _
    rw [← Equiv.prod_comp CCZNodeAuxPacket.hadamardRoster hPair,Fintype.prod_sum_type,Fintype.prod_prod_type]
    rfl
  have hUse (i : Fin 14) : fresh i = useH i * used i :=
    L.originalNodeLoadedResourceTail_placed node member split tr π K child b order hMember i x
  have hParts (i : Fin 14) :
      (∏ g : Fin 3, (∏ m : Bool, L.placedDecoratedMember node π K i g m (order i g) x) *
        L.placedLowerZeroPackets node π K i g x) = used i * passive i := by
    unfold used passive
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    rw [bool_product_chosen_first _ (member node i g)]
    ac_rfl
  have hPassive : L.originalNodePreparedPassiveColumn node member π K order z.2 =
      L.postFourSyndrome node π K x * decoderH * ∏ i, passive i :=
    L.originalNodePreparedPassiveColumn_at node member split tr π K order x
  have hOuter : outer = L.postFourOuter node π K x := L.originalNodeEncoderColumn_postFour node π K x
  have hAux := L.auxRootProduct_eq_postFour gates reports hDigits hSlots node x
  change (∏ a : CCZPreparedAuxJob, L.auxRootColumn gates reports hDigits hSlots node a x) =
    L.postFourOuter node π K x * L.postFourSyndrome node π K x * L.postFourHadamards node π K x *
      ∏ i : Fin 14, ∏ g : Fin 3, (∏ m : Bool, L.placedDecoratedMember node π K i g m (order i g) x) *
        L.placedLowerZeroPackets node π K i g x at hAux
  rw [hAux,hH,hOuter,hPassive]
  simp only [hParts,hUse,Finset.prod_mul_distrib]
  ac_rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
