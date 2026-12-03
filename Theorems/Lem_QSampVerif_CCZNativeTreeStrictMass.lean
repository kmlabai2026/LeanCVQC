import Theorems.Lem_QSampVerif_CCZNativeTreeRosterReplay
import Theorems.Lem_QSampVerif_CCZNativeTreeDecoderMass

set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2048

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation GardenHose CCZGlobalPreparationLayout
open scoped Classical

/-- The strict raw fields and the physical lower-output labels of one
honest invocation, indexed by its decoded logical control triple. -/
abbrev OriginalUseOutcome (v : ℕ) :=
  Reports × (UseBankReports v × (Fin 3 → Fin 2 → Report v))

noncomputable def originalUseOutcomeWeight {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : Reports → UseAuxiliaryPads (Pad (Positions v)))
    (keys : Reports → NativeUseKeys v) (out : OriginalUseOutcome v) : ℝ :=
  let raw := useBankRawRecord out.2.1
  if (decodeNativeUse split tr π (aux out.1) (keys out.1) raw).any (fun b => decide (b.2.2 = out.1)) then
    ‖nativeAcceptedCoeff split tr π (aux out.1) (keys out.1) raw out.2.2‖^2 else 0

/-- Summing all original physical outcomes of an invocation, with each
control choosing its own original member keys, has exactly unit weight. -/
theorem originalUseOutcomeWeight_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : Reports → UseAuxiliaryPads (Pad (Positions v)))
    (keys : Reports → NativeUseKeys v) :
    ∑ z, originalUseOutcomeWeight split tr π aux keys z = 1 := by
  let e := (Equiv.refl Reports).prodCongr ((useBankRawRecordEquiv v).prodCongr (Equiv.refl (Fin 3 → Fin 2 → Report v)))
  let f (q : Reports × (UseRawRecord v × (Fin 3 → Fin 2 → Report v))) :=
    if (decodeNativeUse split tr π (aux q.1) (keys q.1) q.2.1).any (fun b => decide (b.2.2 = q.1)) then
      ‖nativeAcceptedCoeff split tr π (aux q.1) (keys q.1) q.2.1 q.2.2‖^2 else 0
  change (∑ z, f (e z)) = 1
  rw [Equiv.sum_comp e f]
  unfold f
  rw [Fintype.sum_prod_type]
  exact nativeAcceptedCoeff_fiber_selected_weight split tr π aux keys

/-- Strict syndrome and adaptive eleven-H decoder coefficient of the
actual terminal block, with arbitrary honest original keys. -/
noncomputable def originalNodeTailWeight {v : ℕ} (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78)
    (decoderKeys : SyndromeRegisters (Report v) → DecoderPairKeys v)
    (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v) : ℝ :=
  let rotated := runSyndromeKeys syndromeKeys
  let reads := syndromeReportKeys rotated
  if zeroSyndromeAccepted v π reads syndromeRaw then
    ‖referenceSyndromeAmplitude v π reads (zeroSyndromePads v) syndromeRaw‖^2 *
      acceptedTraceWeight (decoderFramePrefix π (decoderKeys syndromeRaw) decoderRaw
        (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys rotated)) 11)
  else 0

theorem originalNodeTailWeight_total {v : ℕ} (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78)
    (decoderKeys : SyndromeRegisters (Report v) → DecoderPairKeys v) :
    ∑ syndromeRaw, ∑ decoderRaw, originalNodeTailWeight π syndromeKeys decoderKeys syndromeRaw decoderRaw = 1 := by
  let next := runSyndromeKeys syndromeKeys
  let keys := syndromeReportKeys next
  let weight (r : SyndromeRegisters (Report v)) :=
    ‖referenceSyndromeAmplitude v π keys (zeroSyndromePads v) r‖^2
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans (honestSyndrome_weight v π keys)
  change (∑ decoderRaw, originalNodeTailWeight π syndromeKeys decoderKeys raw decoderRaw) = weight raw
  unfold originalNodeTailWeight
  change (∑ decoderRaw, if zeroSyndromeAccepted v π keys raw then weight raw *
     acceptedTraceWeight (decoderFramePrefix π (decoderKeys raw) decoderRaw
       (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys next)) 11) else 0) = _
  by_cases h : zeroSyndromeAccepted v π keys raw
  · simp only [if_pos h,← Finset.mul_sum,decoderFramePrefix_totalWeight,mul_one]
  · simp only [if_neg h,Finset.sum_const_zero]
    have hz : weight raw = 0 := by
      unfold weight
      rw [honestSyndrome_reject_zero v π keys raw h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact hz.symm

/-- At each physical node the complete honest branch coefficients already
sum to one with adaptive original input keys. The initialized resource
and measured-coordinate tensor laws identify these weights with physical
branches. -/
theorem originalNodeStrictWeight_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v))
    (aux : Fin 14 → Reports → UseAuxiliaryPads (Pad (Positions v))) (keys : Fin 14 → Reports → NativeUseKeys v)
    (syndrome : (Fin 14 → OriginalUseOutcome v) → RegisterKeys v 78)
    (decoder : (Fin 14 → OriginalUseOutcome v) → SyndromeRegisters (Report v) → DecoderPairKeys v) :
    (∑ used : Fin 14 → OriginalUseOutcome v,
      (∏ i, originalUseOutcomeWeight split tr π (aux i) (keys i) (used i)) *
      (∑ s, ∑ d, originalNodeTailWeight π (syndrome used) (decoder used) s d)) = 1 := by
  simp only [originalNodeTailWeight_total,mul_one]
  let F (i : Fin 14) (q : OriginalUseOutcome v) := originalUseOutcomeWeight split tr π (aux i) (keys i) q
  change (∑ used : Fin 14 → OriginalUseOutcome v, ∏ i, F i (used i)) = 1
  rw [← Fintype.prod_sum F]
  simp only [F,originalUseOutcomeWeight_total,Finset.prod_const_one]

end QSampVerif.TriorthogonalCCZ
