import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeCipherInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalPreparedPassive

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The actual Four resource product and the padded arbitrary child
words assemble to the input of the exact original encoder law. -/
theorem originalNodePostFour_arbitraryCipherColumn
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (η : (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ) :
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      let E := P.originalNodeLoadedInputBasis node member split tr
      let r := (nativeUseLayerInitialEquiv v split tr _ (E x)).2
      let kid (i : Fin 14) (j : Fin 3) := P.decoderPacketReport x (node.childPacket member i j)
      let ph := ∏ i : Fin 14, ∏ j : Fin 3, sign ((child i j).z ⬝ᵥ (kid i j + (child i j).x))
      let clear := fun i j => rawZIndex π (child i j) (kid i j)
      let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        (ph * η clear (r.1,r.2.2)) * P.originalNodePostFourProduct node π K order x := by
  intro hMember x E r kid ph clear ξ
  have H := P.originalNodePostFourProduct_loadedInput node member π K order split tr child b hMember x
  dsimp only at H
  unfold originalNodeArbitraryCipherColumn originalNodeJointCipherColumn
  rw [P.originalNodePreparedJoint_apply,H,P.originalNodePreparedPassiveColumn_split]
  dsimp only [ξ,E,r,kid,ph,clear]
  ac_rfl

/-- The actual prepared Four nodes give the physical arbitrary-child
ciphertext column on the original active and passive wires. -/
theorem originalNodeFourRoots_arbitraryCipherColumn
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (η : (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ) :
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v P.π
    let order (i : Fin 14) (g : Fin 3) := P.auxNodeOriginalOrder gates reports hDigits hSlots node i g
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      let E := P.originalNodeLoadedInputBasis node member split tr
      let r := (nativeUseLayerInitialEquiv v split tr _ (E x)).2
      let kid (i : Fin 14) (j : Fin 3) := P.decoderPacketReport x (node.childPacket member i j)
      let ph := ∏ i : Fin 14, ∏ j : Fin 3, sign ((child i j).z ⬝ᵥ (kid i j + (child i j).x))
      let clear := fun i j => rawZIndex π (child i j) (kid i j)
      let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        (ph * η clear (r.1,r.2.2)) * ∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x := by
  intro K π order hMember x E r kid ph clear ξ
  rw [P.auxRootProduct_eq_postFour gates reports hDigits hSlots node x]
  exact P.originalNodePostFour_arbitraryCipherColumn node member π K order split tr child b η hMember x

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
