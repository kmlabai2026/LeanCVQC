import Theorems.Lem_QSampVerif_CCZNativeOriginalStrictTrajectory
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeModel

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2100

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

attribute [local irreducible] originalNodeDecodedCandidates originalUseDecodedCandidate

variable {v depth : ℕ}

private theorem originalNodeStrict_syndrome (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v)
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (hMember : member node = originalNodeDerivedMembers split tracks π order K child raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys
      (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1 := by
  intro decoded
  have hKeys := originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 member hMember
  rw [show originalNodeSyndromeKeys node member split tracks π K child decoded = _ from hKeys]
  exact hStrict.2.1

private theorem originalNodeLiteralInputs_make (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ)
    (decoded : Fin 14 → UseDecodedRecord)
    (hUse : ∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i))
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
    (hSyn : zeroSyndromeAccepted v π
      (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1)
    (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π K child decoded)))) 11 = some (final,scalar)) :
    Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child raw final scalar decoded) :=
  ⟨⟨hUse,hMember,hSyn,hDecoder⟩⟩

theorem originalNodeLiteralInputs_of_decoder (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ)
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (hMember : member node = originalNodeDerivedMembers split tracks π order K child raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π K child decoded)))) 11 = some (final,scalar) →
    Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child raw final scalar decoded) := by
  dsimp only
  intro hDecode
  exact originalNodeLiteralInputs_make node member split tracks π order K child raw final scalar
    (originalNodeDecodedCandidates split tracks π order K child raw.1)
    (originalNodeStrict_use (split := split) (tracks := tracks) (π := π)
      (aux := K) (keys := child) (secret := order) (raw := raw) (n := node) hStrict)
    (originalNodeStrict_members (split := split) (tracks := tracks) (π := π)
      (node := node) (aux := K) (keys := child) (secret := order) (raw := raw) hMember)
    (originalNodeStrict_syndrome node member split tracks π order K child raw hStrict hMember) hDecode

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
