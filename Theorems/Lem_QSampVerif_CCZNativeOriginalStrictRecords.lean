import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeMass
import Theorems.Lem_QSampVerif_CCZNativeTreeRosterReplay

set_option autoImplicit false
set_option maxRecDepth 11700
set_option maxHeartbeats 3750000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

/-- Decoder value on a given original raw grouped answer. Only the value
on strict reports influences the associated coefficient. -/
def originalUseDecodedCandidate {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (order : Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : RegisterKeys v 6) (raw : UseBankReports v) : UseDecodedRecord :=
  if h : ∃ b, OriginalUseDecoded split tr π i order K keys raw b then h.choose
  else (fun _ => (false,false),(fun _ _ => (false,false)),false,false,false)

theorem originalUseDecodedCandidate_strict {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (order : Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : RegisterKeys v 6) (raw : UseBankReports v)
    (h : ∃ b, OriginalUseDecoded split tr π i order K keys raw b) :
    OriginalUseDecoded split tr π i order K keys raw (originalUseDecodedCandidate split tr π i order K keys raw) := by
  unfold originalUseDecodedCandidate
  rw [dif_pos h]
  exact h.choose_spec

/-- The exact strict family of original node reports, retaining decoded
member decisions and all reported syndrome and decoder information. -/
def OriginalStrictNodeReport {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 6)
    (syndrome : (Fin 14 → UseBankReports v) → RegisterKeys v 78)
    (decoder : (Fin 14 → UseBankReports v) → SyndromeRegisters (Report v) → DecoderPairKeys v)
    (raw : OriginalNodeRecords v) : Prop :=
  (∀ i, ∃ b, OriginalUseDecoded split tr π i (order i) K (keys i) (raw.1 i) b) ∧
    zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (syndrome raw.1))) raw.2.1 ∧
    (decoderFramePrefix π (decoder raw.1 raw.2.1) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys (syndrome raw.1)))) 11).isSome

/-- Outside the strict family the original coefficient is zero, so
summing over strict original raw reports retains all unit mass. -/
theorem originalNodeRecordWeight_zero_outside {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 6)
    (syndrome : (Fin 14 → UseBankReports v) → RegisterKeys v 78)
    (decoder : (Fin 14 → UseBankReports v) → SyndromeRegisters (Report v) → DecoderPairKeys v)
    (raw : OriginalNodeRecords v) (h : ¬ OriginalStrictNodeReport split tr π order K keys syndrome decoder raw) :
    originalNodeRecordWeight split tr π order K keys syndrome decoder raw = 0 := by
  unfold originalNodeRecordWeight
  by_cases hUse : ∀ i, ∃ b, OriginalUseDecoded split tr π i (order i) K (keys i) (raw.1 i) b
  · have hn : ¬ (zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (syndrome raw.1))) raw.2.1 ∧
        (decoderFramePrefix π (decoder raw.1 raw.2.1) raw.2.2
          (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys (syndrome raw.1)))) 11).isSome) :=
      fun ha => h ⟨hUse,ha⟩
    have hTail : originalNodeTailWeight π (syndrome raw.1) (decoder raw.1) raw.2.1 raw.2.2 = 0 := by
      unfold originalNodeTailWeight
      dsimp only
      split
      · rename_i hs
        have hd := hn ∘ And.intro hs
        cases hD : decoderFramePrefix π (decoder raw.1 raw.2.1) raw.2.2
          (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys (syndrome raw.1)))) 11 with
        | none => simp [acceptedTraceWeight]
        | some p => exact (hd (by rw [hD]; rfl)).elim
      · rfl
    rw [hTail,mul_zero]
  · push Not at hUse
    obtain ⟨i,hi⟩ := hUse
    have hx : originalUseRecordWeight split tr π i (order i) K (keys i) (raw.1 i) = 0 := by
      unfold originalUseRecordWeight
      exact dif_neg (fun ⟨b,hb⟩ => hi b hb)
    let w (j : Fin 14) := originalUseRecordWeight split tr π j (order j) K (keys j) (raw.1 j)
    have hProd : (∏ j : Fin 14, w j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (show w i = 0 from hx)
    change (∏ j : Fin 14, w j) * _ = 0
    rw [hProd,zero_mul]

theorem originalNodeRecordWeight_strict_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 6)
    (syndrome : (Fin 14 → UseBankReports v) → RegisterKeys v 78)
    (decoder : (Fin 14 → UseBankReports v) → SyndromeRegisters (Report v) → DecoderPairKeys v) :
    (∑ raw, if OriginalStrictNodeReport split tr π order K keys syndrome decoder raw then
      originalNodeRecordWeight split tr π order K keys syndrome decoder raw else 0) = 1 := by
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans (originalNodeRecordWeight_total split tr π order K keys syndrome decoder)
  split
  · rfl
  · rename_i hn
    exact (originalNodeRecordWeight_zero_outside split tr π order K keys syndrome decoder raw hn).symm

end
end QSampVerif.TriorthogonalCCZ
