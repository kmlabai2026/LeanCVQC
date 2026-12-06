import Theorems.Lem_QSampVerif_CCZNativeOriginalCleanBellMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadCoefficientMass

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev N := 14*10
private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- Every low one-bad accepted cell supplies the original ideal parent
with a nonnegative scalar, and the complete original strict refinement
sum of those scalars is at most the incoming normalized local mass. -/
theorem originalNodeOneBadLow_cleanWeight_le {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (hMagic : nativePlainMass magic ≤ 1)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none) :
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let report (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let w (b : Fin 11 → BellLabel) := (Fintype.card (Fin 11 → Word v) : ℝ)⁻¹ * originalDecoderCleanWeight π old b report
    let c (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b)
        (l : Fin 14 → RegisterBasis v 6) := originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn l
    (∑ s ∈ nativeOriginalSyndromeAccept v π,
      ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b, ∑ l : Fin 14 → RegisterBasis v 6,
        ∑ b' : Fin 11 → BellLabel, ‖c s b y l‖ ^ 2 * w b') ≤ 1 := by
  intro old report w c
  have hUse (i : NativeUseOtherInvocations bad) : nativeUseLayerLocallyLow v i 0 N q :=
    firstOneBadHighRead_none_locallyLow v split bad i i.2 q syn _ hLow
  have hW : (∑ b, w b) ≤ 1 := by
    unfold w
    rw [← Finset.mul_sum]
    exact originalDecoderCleanWeight_normalized_sum_le π cap F old hWidth
  refine le_trans ?_ (originalNodeOneBadBellScalar_total_le v split tr π raw bad q magic syn hUse hMagic)
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro l _
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hW (sq_nonneg ‖c s b y l‖)).trans_eq (mul_one _)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
