import Theorems.Lem_QSampVerif_CCZNativeOriginalCleanFrontier

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev N := 14*10
private abbrev BellWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- The original low decoder gate on one complete physical CCZ-node reply and Pauli record. -/
def originalNodeOneBadFrontierPass {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : Mask v) (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v) : Prop :=
  let BF := originalNodeFieldSuffix F 143
  let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
  let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
  let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
  (∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (BF.raw j)).take cap).length) ∧
    firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn pads = none ∧
    bellPairHistoryPasses v 11 π e f

/-- The normalized clean coefficient in the actual original frontier transition with its exact retired clear label. -/
def originalNodeOneBadFrontierWeight {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b)
    (x : SyndromeRetiredBank v) (decoded : Fin 11 → BellLabel) : ℝ :=
  let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
  let report (j : Fin 11) := originalDecoderClippedBell v cap ((originalNodeFieldSuffix F 143).raw j.val)
  let w := (Fintype.card (Fin 11 → BellWord v) : ℝ)⁻¹ * originalDecoderCleanWeight π old decoded report
  let c := originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn (fun i j => x (i,j))
  if originalNodeOneBadFrontierPass split π cap F bad q syn d then ‖c‖^2 * w else 0

private theorem originalDecoderCleanWeight_nonneg {v : ℕ} (π : Equiv.Perm (Positions v))
    (old : OriginalDecoderOutsidePads v) (decoded : Fin 11 → BellLabel) (report : Fin 11 → BellRecord v) :
    0 ≤ originalDecoderCleanWeight π old decoded report := by
  unfold originalDecoderCleanWeight
  apply Finset.sum_nonneg
  intro p _
  split
  · unfold acceptedTraceWeight
    split <;> positivity
  · exact le_rfl

/-- Every surviving original decoded refinement carries a nonnegative scalar. -/
theorem originalNodeOneBadFrontierWeight_nonneg {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b)
    (x : SyndromeRetiredBank v) (decoded : Fin 11 → BellLabel) :
    0 ≤ originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y x decoded := by
  unfold originalNodeOneBadFrontierWeight
  dsimp only
  split
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (originalDecoderCleanWeight_nonneg π _ _ _))
  · exact le_rfl

/-- At a fixed visible original node history, the complete strict clean refinement sum spends at most one.
The retired ciphertext labels, earlier accepted weights and code permutation can be fixed arbitrarily. -/
theorem originalNodeOneBadFrontierWeight_total_le {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (hMagic : nativePlainMass magic ≤ 1) :
    (∑ s ∈ nativeOriginalSyndromeAccept v π,
      ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
        ∑ x : SyndromeRetiredBank v, ∑ decoded : Fin 11 → BellLabel,
          originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y x decoded) ≤ 1 := by
  by_cases hPass : originalNodeOneBadFrontierPass split π cap F bad q syn d
  · have hRequired := hPass
    obtain ⟨hWidth,hLow,_⟩ := hRequired
    let E : SyndromeRetiredBank v ≃ (Fin 14 → RegisterBasis v 6) := Equiv.curry _ _ _
    let BF := originalNodeFieldSuffix F 143
    have hTotal := originalNodeOneBadLow_cleanWeight_le split tr π cap BF raw bad q syn d magic hMagic hWidth hLow
    simp only [originalNodeOneBadFrontierWeight,if_pos hPass]
    refine le_trans (le_of_eq ?_) hTotal
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let report (j : Fin 11) := originalDecoderClippedBell v cap (BF.raw j.val)
    let cell (l : Fin 14 → RegisterBasis v 6) (decoded : Fin 11 → BellLabel) :=
      ‖originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn l‖^2 *
        ((Fintype.card (Fin 11 → BellWord v) : ℝ)⁻¹ * originalDecoderCleanWeight π old decoded report)
    exact E.sum_comp (fun l => ∑ decoded, cell l decoded)
  · simp only [originalNodeOneBadFrontierWeight,if_neg hPass,Finset.sum_const_zero,zero_le_one]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
