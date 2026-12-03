import Theorems.Lem_QSampVerif_CCZNativeHonestReplayData

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection

private theorem nativeUseLaterHRaw_eq {v : ℕ} (g : Fin 3) (raw : CCZGlobalPreparationLayout.UseBankReports v) :
    CCZGlobalPreparationLayout.nativeUseLaterHRaw g raw = (useBankRawRecord raw).1 g.succ := by
  fin_cases g <;> rfl

private theorem nativeUseDirectZRaw_eq {v : ℕ} (z : Fin 2) (raw : CCZGlobalPreparationLayout.UseBankReports v) :
    CCZGlobalPreparationLayout.nativeUseDirectZRaw z raw = (useBankRawRecord raw).2.2 z.succ := by
  fin_cases z <;> rfl

/-- Accepted original reports give the mandatory later H labels with
the exact native working key at that cut. -/
theorem literalUseReplayAux_acceptH {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (b : UseDecodedRecord)
    (h : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (g : Fin 3) :
    let aux := literalUseReplayAux split tr π p b
    let s := nativeUseLaterHCut g
    let k := nativeUseBoundaryWorkingKeys split tr π p b s.castSucc
    decodeBell v π (k (nativeUseLaterHSite g)) (aux.hadamard g.succ 0)
      (CCZGlobalPreparationLayout.nativeUseLaterHRaw g raw) = some (b.1 g.succ) := by
  intro aux s k
  rw [nativeUseLaterHRaw_eq]
  have he := (decodeNativeUse_eq_some_iff_groups split tr π (originalNativeUseAux p) (originalNativeUseKeys p)
    (useBankRawRecord raw) b).mp h (.hadamard g.succ)
  fin_cases g <;> exact he

/-- Accepted original reports give both strict direct Z results on the
last live slot of the corresponding native working chart. -/
theorem literalUseReplayAux_acceptZ {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (b : UseDecodedRecord)
    (h : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (z : Fin 2) :
    let s := nativeUseZCut z
    let k := nativeUseBoundaryWorkingKeys split tr π p b s.castSucc ∘ finCongr (nativeUseZ_count z)
    decodeRawZ (strictDecZ (Steane.checks v)) π (k (Fin.last _))
      (CCZGlobalPreparationLayout.nativeUseDirectZRaw z raw) = some (useDecodedBit b.2.2 z.succ) := by
  intro s k
  rw [nativeUseDirectZRaw_eq]
  have he := (decodeNativeUse_eq_some_iff_groups split tr π (originalNativeUseAux p) (originalNativeUseKeys p)
    (useBankRawRecord raw) b).mp h (.direct z.succ)
  fin_cases z <;> exact he

end QSampVerif.TriorthogonalCCZ
