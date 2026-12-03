import Theorems.Lem_QSampVerif_CCZNativeOriginalUseMass
import Theorems.Lem_QSampVerif_CCZNativeTreeStrictMass

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

/-- The scalar coefficient of an original raw invocation outcome, after
summing the two lower-track output packets at all three controlled calls. -/
noncomputable def originalUseRecordWeight {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (order : Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) : ℝ :=
  if h : ∃ b, OriginalUseDecoded split tr π i order K incoming raw b then
    let p := nodeUseOriginalPads tr (orderedNativeUseMembers (useDecodedBit h.choose.2.2) order) i K incoming
    ∑ lower, ‖nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) lower‖^2
  else 0

theorem originalUseRecordWeight_eq {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (order : Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (b : UseDecodedRecord)
    (h : OriginalUseDecoded split tr π i order K incoming raw b) :
    let p := nodeUseOriginalPads tr (orderedNativeUseMembers (useDecodedBit b.2.2) order) i K incoming
    originalUseRecordWeight split tr π i order K incoming raw =
      ∑ lower, ‖nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) lower‖^2 := by
  intro p
  let hPass : ∃ b, OriginalUseDecoded split tr π i order K incoming raw b := ⟨b,h⟩
  have he := originalUseDecoded_subsingleton split tr π i order K incoming raw hPass.choose_spec h
  unfold originalUseRecordWeight
  rw [dif_pos hPass,he]

/-- Original raw invocation words have unit total mass. No classical
control label is counted a second time. -/
theorem originalUseRecordWeight_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (order : Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6) :
    ∑ raw, originalUseRecordWeight split tr π i order K incoming raw = 1 := by
  let p (bits : Reports) := nodeUseOriginalPads tr (orderedNativeUseMembers (useDecodedBit bits) order) i K incoming
  let aux (bits : Reports) := originalNativeUseAux (p bits)
  let key (bits : Reports) := originalNativeUseKeys (p bits)
  let check (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
    decodeNativeUse split tr π (aux bits) (key bits) (useBankRawRecord raw)
  let valid := OriginalUseDecoded split tr π i order K incoming
  let weight (raw : CCZGlobalPreparationLayout.UseBankReports v) (bits : Reports) :=
    ∑ lower, originalUseOutcomeWeight split tr π aux key (bits,(raw,lower))
  have h := originalUseOutcomeWeight_total split tr π aux key
  have h' : ∑ bits : Reports, ∑ raw, weight raw bits = 1 := by
    rw [← h,Fintype.sum_prod_type (fun z : OriginalUseOutcome v => originalUseOutcomeWeight split tr π aux key z)]
    exact Finset.sum_congr rfl (fun bits _ => (Fintype.sum_prod_type
      (fun p : UseBankReports v × (Fin 3 → Fin 2 → Report v) =>
        originalUseOutcomeWeight split tr π aux key (bits,p))).symm)
  clear h

  rw [Finset.sum_comm] at h'
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans h'
  have pick (bits : Reports) (h : (check bits raw).any (fun b => decide (b.2.2 = bits))) :
      ∃ b, valid raw b ∧ b.2.2 = bits := by
    cases hCheck : check bits raw with
    | none => simp only [hCheck,Option.any_none,Bool.false_eq_true] at h
    | some b =>
      have hb : b.2.2 = bits := by simpa only [hCheck,Option.any_some,decide_eq_true_eq] using h
      refine ⟨b,?_,hb⟩
      change check b.2.2 raw = some b
      rwa [hb]
  have hZero (bits : Reports) (h : ¬ (check bits raw).any (fun b => decide (b.2.2 = bits))) : weight raw bits = 0 := by
    unfold weight originalUseOutcomeWeight
    change (∑ lower : Fin 3 → Fin 2 → Report v, if (check bits raw).any (fun b => decide (b.2.2 = bits)) then _ else 0) = _
    simp only [if_neg h,Finset.sum_const_zero]
  by_cases hp : ∃ b, valid raw b
  · rw [Finset.sum_eq_single hp.choose.2.2]
    · have hCheck : check hp.choose.2.2 raw = some hp.choose := hp.choose_spec
      have hBranch : (check hp.choose.2.2 raw).any (fun b => decide (b.2.2 = hp.choose.2.2)) := by
        simp only [hCheck,Option.any_some,decide_true]
      rw [originalUseRecordWeight_eq split tr π i order K incoming raw hp.choose hp.choose_spec]
      unfold weight originalUseOutcomeWeight
      change _ = ∑ lower : Fin 3 → Fin 2 → Report v, if (check hp.choose.2.2 raw).any (fun b => decide (b.2.2 = hp.choose.2.2))
        then _ else 0
      simp only [if_pos hBranch]
      rfl
    · intro bits _ hNe
      apply hZero bits
      intro hb
      obtain ⟨b,hb,hBit⟩ := pick bits hb
      have he := originalUseDecoded_subsingleton split tr π i order K incoming raw hb hp.choose_spec
      exact hNe (hBit.symm.trans (congrArg (fun z : UseDecodedRecord => z.2.2) he))
    · simp
  · unfold originalUseRecordWeight
    rw [dif_neg hp,Finset.sum_eq_zero]
    intro bits _
    exact hZero bits (fun hb => by obtain ⟨b,hb,_⟩ := pick bits hb; exact hp ⟨b,hb⟩)

/-- Every strict report of the 154-command node, with raw-only injection
words and the syndrome and decoder reports in their physical orders. -/
abbrev OriginalNodeRecords (v : ℕ) :=
  (Fin 14 → CCZGlobalPreparationLayout.UseBankReports v) ×
    (SyndromeRegisters (Report v) × (Fin 11 → BellRecord v))

noncomputable instance originalNodeTailReportFintype (v : ℕ) :
    Fintype (SyndromeRegisters (Report v) × (Fin 11 → BellRecord v)) := by
  letI : Fintype (Fin 11 → BellRecord v) := Pi.instFintype
  letI : Fintype (SyndromeRegisters (Report v)) := instFintypeProd _ _
  exact instFintypeProd _ _

/-- The full original node coefficient distribution, indexed only by
actual raw reports. Syndrome and decoder keys may depend on the
complete earlier physical injection reports. -/
noncomputable def originalNodeRecordWeight {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 6)
    (syndrome : (Fin 14 → CCZGlobalPreparationLayout.UseBankReports v) → RegisterKeys v 78)
    (decoder : (Fin 14 → CCZGlobalPreparationLayout.UseBankReports v) → SyndromeRegisters (Report v) → DecoderPairKeys v)
    (raw : OriginalNodeRecords v) : ℝ :=
  (∏ i : Fin 14, originalUseRecordWeight split tr π i (order i) K (keys i) (raw.1 i)) *
    originalNodeTailWeight π (syndrome raw.1) (decoder raw.1) raw.2.1 raw.2.2

theorem originalNodeRecordWeight_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 6)
    (syndrome : (Fin 14 → CCZGlobalPreparationLayout.UseBankReports v) → RegisterKeys v 78)
    (decoder : (Fin 14 → CCZGlobalPreparationLayout.UseBankReports v) → SyndromeRegisters (Report v) → DecoderPairKeys v) :
    ∑ raw, originalNodeRecordWeight split tr π order K keys syndrome decoder raw = 1 := by
  have h (r : Fin 14 → UseBankReports v) :
      (∑ p : SyndromeRegisters (Report v) × (Fin 11 → BellRecord v),
        originalNodeRecordWeight split tr π order K keys syndrome decoder (r,p)) =
          ∏ i, originalUseRecordWeight split tr π i (order i) K (keys i) (r i) := by
    rw [Fintype.sum_prod_type]
    unfold originalNodeRecordWeight
    simp only [← Finset.mul_sum,originalNodeTailWeight_total,mul_one]
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  rw [← Fintype.prod_sum]
  simp only [originalUseRecordWeight_total,Finset.prod_const_one]

end QSampVerif.TriorthogonalCCZ
