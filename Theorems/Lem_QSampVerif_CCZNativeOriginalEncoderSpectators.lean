import Theorems.Lem_QSampVerif_CCZNativeOriginalPlacedMagicInput
import Theorems.Lem_QSampVerif_CCZNativeNodePreparedBasis
import Theorems.Lem_QSampVerif_CCZNativeOriginalLayerReplay
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReplay

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9600
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private noncomputable abbrev Encoder := CCZTreeNode.placePackets (cczEncoderPacket node) P.place

private theorem encoderPlace_subset_fullBank : Set.range (P.Encoder node) ⊆ Set.range (P.fullBankPlace node member) := by
  rw [P.fullBankPlace_range node member]
  rintro _ ⟨⟨j,w⟩,rfl⟩
  let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  let a := CCZNodeAuxPacket.outer (E.symm j).1 (E.symm j).2
  exact ⟨.inr (node,a),w,node.owned_mem_honestNodePackets member a,rfl⟩

private theorem originalEncoder_outsidePacket (q : CCZTreePacket depth) (w : Fin (3*7^v))
    (hq : ∀ j, cczEncoderPacket node j ≠ q) : P.place (q,w) ∉ Set.range (P.Encoder node) := by
  rintro ⟨⟨j,u⟩,he⟩
  have h : P.place (cczEncoderPacket node j,u) = P.place (q,w) := he
  exact hq j (congrArg Prod.fst (P.place.injective h))

/-- The original round-zero encoder acts only on the 42 data packets.
Every loaded H/CNOT row, unopened resource, inactive member and
outside reference coordinate remains on the same physical wire. -/
theorem originalNodeLoadedInputBasis_encoderSpectators
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x y : Qubits ambient)
    (h : ∀ w, w ∉ Set.range (P.Encoder node) → x w = y w) :
    let A := P.originalNodeLoadedInputBasis node member split tr
    let E := nativeUseLayerInitialEquiv v split tr (P.OriginalNodeLoadedReference node member)
    let u := E (A x)
    let z := E (A y)
    (∀ i : Fin 14, (u.1 i).2 = (z.1 i).2) ∧ u.2 = z.2 := by
  intro A E u z
  have hPacket (p : NativeNodeFullBank) (hp : ∀ j, cczEncoderPacket node j ≠ node.fullBankPacket member p) :
      (P.fullNodeBankBasis node member x).1 p = (P.fullNodeBankBasis node member y).1 p := by
    funext t
    rw [P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    exact congrArg packetBit (h _ (P.originalEncoder_outsidePacket node _ _ hp))
  have hTail (i : Fin 14) : (u.1 i).2 = (z.1 i).2 := by
    change ((E (A x)).1 i).2 = ((E (A y)).1 i).2
    rw [P.originalNodeLoadedInputBasis_aux,P.originalNodeLoadedInputBasis_aux]
    apply congrArg (fun f => (targetCCZLoadedAuxEquiv v split tr (member node i) f).1)
    funext a
    apply hPacket
    intro j
    change cczEncoderPacket node j ≠ node.useBankPacket member i (targetCCZLocalBank.symm (.inr a))
    rw [← originalUseBankPacket_eq]
    change cczEncoderPacket node j ≠ .inr (node,nodeUseAuxAddress i a)
    exact encoderPacket_ne_relativeAux node j i a
  have hInactive : u.2.1 = z.2.1 := by
    funext i g a
    change (A x).2.1 i g a = (A y).2.1 i g a
    rw [P.originalNodeLoadedInputBasis_inactive,P.originalNodeLoadedInputBasis_inactive]
    apply hPacket
    intro j
    change cczEncoderPacket node j ≠ .inr (node,nodeUseAuxAddress i (.gadget g ((!(member node i g),a.1),a.2)))
    exact encoderPacket_ne_relativeAux node j i (.gadget g ((!(member node i g),a.1),a.2))
  have hFresh : u.2.2.1 = z.2.2.1 := by
    funext f
    change (A x).2.2.1 f = (A y).2.2.1 f
    rw [P.originalNodeLoadedInputBasis_fresh,P.originalNodeLoadedInputBasis_fresh]
    exact hPacket _ (fun j => postUseFresh_ne_encoderPacket node j f)
  have hOutside : u.2.2.2 = z.2.2.2 := by
    have hi := P.encoderPlace_subset_fullBank node member
    change (E (A x)).2.2.2 = (E (A y)).2.2.2
    unfold A originalNodeLoadedInputBasis
    simp only [Equiv.trans_apply]
    change (P.fullNodeBankBasis node member x).2 = (P.fullNodeBankBasis node member y).2
    funext w
    change x w.val = y w.val
    exact h w.val (fun hp => w.2 (hi hp))
  exact ⟨hTail,Prod.ext hInactive (Prod.ext hFresh hOutside)⟩

/-- The child magic coordinates are spectators of the original
round-zero encoder even when the chosen child comes from a lower node. -/
theorem originalNodeEncoder_child_fixed (x y : Qubits ambient)
    (h : ∀ w, w ∉ Set.range (P.Encoder node) → x w = y w) (i : Fin 14) (j : Fin 3) :
    P.decoderPacketReport x (node.childPacket member i j) = P.decoderPacketReport y (node.childPacket member i j) := by
  funext t
  apply congrArg packetBit
  apply h
  apply P.originalEncoder_outsidePacket node
  intro a he
  exact node.childPacket_ne_fresh member i j _ he.symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
