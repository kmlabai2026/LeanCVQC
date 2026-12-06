import Theorems.Lem_QSampVerif_CCZNativeOriginalOpenedNodeDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryNodeActiveDensity

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- For the original arbitrary accepted node, the consumed key and
inactive output key averages produce the same coherent surviving
physical parent. This includes literal short replies, whose accepted
density is zero. The original lower bank is still carried. -/
theorem originalNodeOpenedPhysicalDensity_activeAverage {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Spectator node member)] [DecidableEq (P.Spectator node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (decoded : Fin 11 → BellLabel)
    (unused : OriginalNodeUnopenedKeys v) (η : (Fin 14 → RegisterBasis v 3) → P.Passive node member → ℂ)
    (records : Fin 14 → UseBankReports v) (lower : Lower v)
    (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3) :
    let G' := P.originalNodeEncoderOuter node member split tr F G
    let ξ := P.originalNodeClearWorkingInput node member η
    (Fintype.card (Inactive v) : ℂ)⁻¹ • ∑ i : Inactive v,
      P.originalNodeOpenedConsumedDensity node member split tr π b decoded unused η lower cap F G i live =
    if ∀ k : Fin N, nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length then
      P.originalNodeAfterEncoderUseSum node member split tr π b records lower cap F G' ξ
        (fun _ => P.originalNodeArbitraryTailActiveDensity node member π cap F decoded live)
    else 0 := by
  intro G' ξ
  let Width := ∀ k : Fin N, nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length
  change _ = if Width then _ else 0
  by_cases hw : Width
  · have h (i : Inactive v) := P.originalNodeOpenedPhysicalDensity_consumedAverage node member split tr π b decoded
      unused η records lower cap F hw G i live
    dsimp only at h
    simp only [if_pos hw,h,originalNodeAfterEncoderClearDensity,originalNodeAfterEncoderUseSum,
      originalNodeAfterEncoderHistories]
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply P.originalNodeArbitraryTailClearDensity_active
  · have h (i : Inactive v) := P.originalNodeOpenedConsumedDensity_zero_of_short node member split tr π b decoded
      unused η lower cap F G i live hw
    simp only [if_neg hw,h,Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
