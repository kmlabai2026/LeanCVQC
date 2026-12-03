import Theorems.Lem_QSampVerif_ProtocolCCZUseStageReplay
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalPacketKeys
import Theorems.Lem_QSampVerif_CCZNativePlacedContext

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open HonestSourceEval

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Give the verifier's typed replay exactly the global physical roles and
original accepted key origins emitted by the public packet-context compiler. -/
noncomputable def typedPacketContext {reads writes : ℕ}
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) : NativeCCZPlacedUse v reads writes ambient P.roster :=
  ⟨CCZTreeNode.placePackets read P.place,CCZTreeNode.placePackets write P.place,
    fun r => P.originalPacketKey (read r) hDigits,fun r => P.originalPacketKey (write r) hDigits⟩

theorem typedPacketContext_code {reads writes : ℕ}
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) :
    (P.typedPacketContext read write hDigits).code = P.packetContext read write := by
  unfold typedPacketContext NativeCCZPlacedUse.code cczPlacedKeyContext packetContext cczOriginWords
  simp only [P.originalPacketKey_code]

private theorem packetContext_castWrite {reads a b : ℕ} (h : b = a)
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin a ↪ CCZTreePacket depth) :
    P.packetContext read ((finCongr h).toEmbedding.trans write) = P.packetContext read write := by
  cases h
  rfl

/-- The literal circuit and the complete private replay use the same
ten placement charts, including the four-member-plus-correction cuts. -/
noncomputable def typedUseContext (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (stage : Fin 10)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) :
    NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient P.roster :=
  P.typedPacketContext (node.readRole member split tracks i stage)
    ((finCongr (cczUseWriteRoleCount_eq tracks i stage).symm).toEmbedding.trans
      (node.updateRole member tracks i stage)) hDigits

theorem typedUseContext_code (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (stage : Fin 10)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) :
    (P.typedUseContext split tracks node member i stage hDigits).code =
      P.packetContext (node.readRole member split tracks i stage) (node.updateRole member tracks i stage) := by
  unfold typedUseContext
  rw [P.typedPacketContext_code,P.packetContext_castWrite]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
