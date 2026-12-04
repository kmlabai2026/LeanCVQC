import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderMagicRows
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPlacedInput

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Classical Matrix

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem decoderFinalPacket_receiver (g : Fin 11) :
    node.decoderWorkingPackets member 11 (decoderHData g) = .inr (node,CCZNodeAuxPacket.decoderH g 1) := by
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 11
    (finProdFinEquiv.symm (finProdFinEquiv (decoderHadamardWire g)))) = _
  rw [Equiv.symm_apply_apply]
  unfold CCZNodeAuxPacket.decoderPacketAfter
  have hi : decoderHadamards.idxOf (decoderHadamardWire g) = g.val :=
    decoderHadamards_nodup.idxOf_getElem g.val g.isLt
  have h : decoderHadamards.idxOf (decoderHadamardWire g) < (11 : Fin 12).val := hi ▸ g.isLt
  rw [dif_pos h]
  exact congrArg (fun j : Fin 11 => Sum.inr (node,CCZNodeAuxPacket.decoderH j 1)) (Fin.ext hi)

private theorem decoderFinalPacket_existing (j : OriginalDecoderOutsideData) :
    node.decoderWorkingPackets member 11 j.val = node.decoderWorkingPackets member 0 j.val := by
  let slot : Fin 3 × Fin 14 := finProdFinEquiv.symm j.val
  have hNo : ¬ decoderHadamards.idxOf slot < (11 : Fin 12).val := by
    intro h
    let g : Fin 11 := ⟨decoderHadamards.idxOf slot,h⟩
    have hg : decoderHadamardWire g = slot := List.getElem_idxOf (show decoderHadamards.idxOf slot < decoderHadamards.length from h)
    apply j.2
    let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
    have hSlot : E slot = j.val := by
      change E (E.symm j.val) = j.val
      exact E.apply_symm_apply j.val
    exact ⟨g,(congrArg E hg).trans hSlot⟩
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 11 slot) =
    Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 0 slot)
  rw [CCZNodeAuxPacket.decoderPacketAfter_zero]
  unfold CCZNodeAuxPacket.decoderPacketAfter
  rw [dif_neg hNo]

/-- Retained decoder chart at the literal terminal physical placement.
The original eleven receivers replace exactly the consumed old data
packets, and all other data packets occupy their original positions. -/
theorem originalDecoderWorkingOutput_physical (z : Qubits ambient) :
    let S := P.syndromePlace node member
    let a (j : Fin 42) := P.decoderPacketReport z (node.decoderWorkingPackets member 0 j)
    let r := (ambientPacketBasis S z).2
    let x := P.originalDecoderFullInputBasis node member (a,r)
    originalDecoderWorkingOutput x.2 = P.decoderWorkingReport node member 11 z := by
  intro S a r x
  funext j
  by_cases h : j ∈ Set.range originalDecoderDataSlots
  · obtain ⟨g,rfl⟩ := h
    have hA : originalDecoderWorkingOutput x.2 (decoderHData g) = x.2.2.1 g :=
      selectedRegister_symm_used originalDecoderDataSlots _ _ g
    change originalDecoderWorkingOutput x.2 (decoderHData g) = P.decoderPacketReport z (node.decoderWorkingPackets member 11 (decoderHData g))
    rw [hA,decoderFinalPacket_receiver node member g]
    funext u
    have hP := P.originalDecoderRetainedBasis_secondFresh node member (P.originalDecoderSyndromeBasis node member (a,r)).2 g u
    change x.2.2.1 g u = packetBit (r (P.originalDecoderSecondFreshPlace node member (g,finProdFinEquiv u)).val) at hP
    rw [hP]
    let w := (P.originalDecoderSecondFreshPlace node member (g,finProdFinEquiv u)).val
    change packetBit ((ambientPacketBasis S z).2 w) = packetBit (z w.val)
    exact congrArg packetBit (ambientPacketBasis_unused S z w)
  · let w : OriginalDecoderOutsideData := ⟨j,h⟩
    have hA : originalDecoderWorkingOutput x.2 j = x.2.1 w :=
      selectedRegister_symm_unused originalDecoderDataSlots _ _ w
    change originalDecoderWorkingOutput x.2 j = P.decoderPacketReport z (node.decoderWorkingPackets member 11 w.val)
    rw [hA,decoderFinalPacket_existing node member w]
    rfl

/-- The three terminal magic packets in the original clean decoder row
are exactly the public members retained as inputs by the parent node. -/
theorem originalDecoderWorkingOutput_retained (z : Qubits ambient) (j : Fin 3) :
    let S := P.syndromePlace node member
    let a (i : Fin 42) := P.decoderPacketReport z (node.decoderWorkingPackets member 0 i)
    let x := P.originalDecoderFullInputBasis node member (a,(ambientPacketBasis S z).2)
    originalDecoderWorkingOutput x.2 (firstCandidateAddress j) =
      P.decoderPacketReport z (node.retainedPacket member j) := by
  intro S a x
  have h := P.originalDecoderWorkingOutput_physical node member z
  dsimp only at h
  change originalDecoderWorkingOutput x.2 = _ at h
  rw [h]
  change P.decoderPacketReport z (node.decoderWorkingPackets member 11 (firstCandidateAddress j)) = _
  rw [node.decoderWorkingPackets_terminal]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
