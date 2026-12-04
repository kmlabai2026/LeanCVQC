import Theorems.Lem_QSampVerif_ProtocolCCZLiteralAcceptedTrajectory
import Theorems.Lem_QSampVerif_CCZNativeOriginalStaticReadout

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7800

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}

/-- Recover the original strict syndrome and the exact updated key state
from the same complete clipped native reply used by the actual verifier. -/
theorem roundAdvance_syndrome_literal (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) (raw : Str) (s t : NativeCCZKeyState v) :
    let member := cczStateMembers first s.verifierState
    let place := P.typedPacketContext (node.syndromePacket member) (node.decoderInputPacket member) hDigits
    let keys := runSyndromeKeys (place.readKeys s)
    let record := nativeSyndromeRawEquiv v (fun i => raw.getD i.val false)
    P.roundAdvance split tracks node first π orders hDigits ⟨141,by decide⟩ raw s = some t ↔
      36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys keys) record ∧
      place.applyPatch s (some (syndromeDataKeys keys)) = some t := by
  intro member place keys record
  unfold CCZGlobalPreparationLayout.roundAdvance
  rw [cczDistillationRoundAt_syndrome]
  change place.applyPatch s (nativeCCZAuthenticatedSyndromeKeys π (place.readKeys s) raw) = some t ↔ _
  unfold nativeCCZAuthenticatedSyndromeKeys
  change place.applyPatch s (if 36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys keys) record
    then some (syndromeDataKeys keys) else none) = some t ↔ _
  by_cases h : 36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys keys) record
  · rw [if_pos h]
    simp only [h.1,h.2,true_and]
  · rw [if_neg h,← and_assoc]
    simp only [NativeCCZPlacedUse.applyPatch,Option.map_none,reduceCtorEq,h,false_and]

/-- Recover the exact original decoder Bell record, full width and
retained H-frame update from a passing literal verifier round. -/
theorem roundAdvance_decoderH_literal (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) (g : Fin 11) (raw : Str) (s t : NativeCCZKeyState v) :
    let member := cczStateMembers first s.verifierState
    let place := P.typedPacketContext (cczDecoderHKeyPacket node member g) (cczDecoderHRecipient node g) hDigits
    let keys := place.readKeys s
    let record := nativeSingleBellRawEquiv v (fun i => raw.getD i.val false)
    P.roundAdvance split tracks node first π orders hDigits
      ⟨143+g.val,by have := g.isLt; unfold cczDistillationNodeRounds; omega⟩ raw s = some t ↔
      2*(3*7^v) ≤ raw.length ∧ ∃ b, decodeBell v π (keys 0) (keys 1) record = some b ∧
        place.applyPatch s (some (fun _ => absorbLogicalFrame π (keys 2) b.1 b.2)) = some t := by
  intro member place keys record
  unfold CCZGlobalPreparationLayout.roundAdvance
  rw [cczDistillationRoundAt_hadamard]
  change place.applyPatch s (nativeCCZAuthenticatedHKeys π keys 0 1 (keys 2) raw) = some t ↔ _
  unfold nativeCCZAuthenticatedHKeys
  change place.applyPatch s (if 2*(3*7^v) ≤ raw.length then
    (decodeBell v π (keys 0) (keys 1) record).map (fun b _ => absorbLogicalFrame π (keys 2) b.1 b.2)
    else none) = some t ↔ _
  by_cases h : 2*(3*7^v) ≤ raw.length
  · rw [if_pos h]
    simp only [h,true_and]
    cases hDecode : decodeBell v π (keys 0) (keys 1) record with
    | none => simp only [Option.map_none,NativeCCZPlacedUse.applyPatch,reduceCtorEq,false_and,exists_false]
    | some b =>
      simp only [Option.map_some,Option.some.injEq]
      exact ⟨fun ht => ⟨b,rfl,ht⟩,fun ⟨_,rfl,ht⟩ => ht⟩
  · rw [if_neg h]
    simp only [NativeCCZPlacedUse.applyPatch,Option.map_none,reduceCtorEq,h,false_and]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
