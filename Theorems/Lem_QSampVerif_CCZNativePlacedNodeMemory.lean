import Theorems.Lem_QSampVerif_CCZNativePlacedSyndromeReference

set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Coordinates disjoint from every command that follows the transversal
use layer in the original node. -/
abbrev NativeNodeMemory :=
  {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member) ∧
    j ∉ Set.range (P.outerDecoderPlace node member) ∧
    ∀ g, j ∉ Set.range (P.decoderBellPlace node member g)} → Bool

/-- Read the original untouched node reference. -/
def nodeMemoryWord (x : Qubits ambient) : P.NativeNodeMemory node member := fun j => x j.1

private theorem canonicalFiber_agrees {roles : ℕ} (q : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (j : {j : Fin ambient // j ∉ Set.range q}) :
    (ambientPacketBasis q).symm (0,(ambientPacketBasis q x).2) j.1 = x j.1 := by
  let y := (ambientPacketBasis q).symm (0,(ambientPacketBasis q x).2)
  have h := ambientPacketBasis_unused q y j
  have hq : ambientPacketBasis q y = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  rw [hq] at h
  exact h.symm

theorem nodeMemoryWord_syndrome (x : Qubits ambient) :
    P.nodeMemoryWord node member (P.syndromeInputFiberBase node member x) = P.nodeMemoryWord node member x := by
  funext j
  exact canonicalFiber_agrees (P.syndromePlace node member) x ⟨j.1,j.2.1⟩

theorem nodeMemoryWord_outer (x : Qubits ambient) :
    P.nodeMemoryWord node member (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = P.nodeMemoryWord node member x := by
  funext j
  exact canonicalFiber_agrees (P.outerDecoderPlace node member) x ⟨j.1,j.2.2.1⟩

theorem nodeMemoryWord_bell (g : Fin 11) (x : Qubits ambient) :
    P.nodeMemoryWord node member (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = P.nodeMemoryWord node member x := by
  funext j
  exact P.decoderFiberBase_agrees node member g x j.1 (j.2.2.2 g)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
