import Theorems.Lem_QSampVerif_CCZNativeLocalRecordChart

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1550000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZInjection
open scoped BigOperators Classical

private abbrev BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- The strict honest scalar on an original bank basis. The saved raw
report is projected in the computational basis and the lower tracks remain
coherent physical coordinates. -/
noncomputable def nativeLocalUseCoeff {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (keys : NativeUseKeys v)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (a : BankBasis v) : ℂ :=
  let k := (localUseRecordBasis v split tracks selected i a).1
  if k.1 = raw then nativeAcceptedCoeff split tracks π aux keys (useBankRawRecord raw) k.2 else 0

theorem nativeLocalUseCoeff_reject {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (keys : NativeUseKeys v)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (a : BankBasis v)
    (hReject : decodeNativeUse split tracks π aux keys (useBankRawRecord raw) = none) :
    nativeLocalUseCoeff split tracks selected i π aux keys raw a = 0 := by
  unfold nativeLocalUseCoeff nativeAcceptedCoeff
  simp only [hReject,Option.elim_none,ite_self]

/-- The norm identity allows the actual measured coordinates to be
chosen from the saved raw report. For each branch, the remaining physical
amplitude may have its own reference chart and norm. -/
theorem nativeLocalUseCoeff_adaptive_mass {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : CCZGlobalPreparationLayout.UseBankReports v → Fin 3 → Bool) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (keys : NativeUseKeys v)
    (residual : ∀ raw, (LocalUseRecordComplement split tracks (selected raw) i → Report v) → ℂ) :
    (∑ raw : CCZGlobalPreparationLayout.UseBankReports v, ∑ a : BankBasis v,
      ‖nativeLocalUseCoeff split tracks (selected raw) i π aux keys raw a *
        residual raw (localUseRecordBasis v split tracks (selected raw) i a).2‖ ^ 2) =
      ∑ raw : CCZGlobalPreparationLayout.UseBankReports v,
        (∑ down : Fin 3 → Fin 2 → Report v, ‖nativeAcceptedCoeff split tracks π aux keys (useBankRawRecord raw) down‖ ^ 2) *
          (∑ r, ‖residual raw r‖ ^ 2) := by
  apply Finset.sum_congr rfl
  intro raw _
  let e := localUseRecordBasis v split tracks (selected raw) i
  rw [← Equiv.sum_comp e.symm]
  simp only [nativeLocalUseCoeff,e,Equiv.apply_symm_apply,norm_mul,mul_pow,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single raw]
  · simp only [if_true,← Finset.mul_sum,← Finset.sum_mul]
  · intro r _ h
    simp only [if_neg h,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,Finset.sum_const_zero]
  · simp

/-- A normalized retained factor on each actual selected chart yields total
mass one, even when that chart changes with the strict raw outcome. -/
theorem nativeLocalUseCoeff_adaptive_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : CCZGlobalPreparationLayout.UseBankReports v → Fin 3 → Bool) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (keys : NativeUseKeys v)
    (residual : ∀ raw, (LocalUseRecordComplement split tracks (selected raw) i → Report v) → ℂ)
    (hResidual : ∀ raw, (∑ r, ‖residual raw r‖ ^ 2) = 1) :
    (∑ raw : CCZGlobalPreparationLayout.UseBankReports v, ∑ a : BankBasis v,
      ‖nativeLocalUseCoeff split tracks (selected raw) i π aux keys raw a *
        residual raw (localUseRecordBasis v split tracks (selected raw) i a).2‖ ^ 2) = 1 := by
  rw [nativeLocalUseCoeff_adaptive_mass]
  simp only [hResidual,mul_one]
  simpa only [Fintype.sum_prod_type] using useBankNativeAcceptedCoeff_total split tracks π aux keys

/-- The normalized native scalar mass lies entirely in the accepted
literal raw report fibers. -/
theorem nativeLocalUseCoeff_adaptive_accepted {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : CCZGlobalPreparationLayout.UseBankReports v → Fin 3 → Bool) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (keys : NativeUseKeys v)
    (residual : ∀ raw, (LocalUseRecordComplement split tracks (selected raw) i → Report v) → ℂ)
    (hResidual : ∀ raw, (∑ r, ‖residual raw r‖ ^ 2) = 1) :
    (∑ raw : CCZGlobalPreparationLayout.UseBankReports v,
      if (decodeNativeUse split tracks π aux keys (useBankRawRecord raw)).isSome then
        ∑ a : BankBasis v, ‖nativeLocalUseCoeff split tracks (selected raw) i π aux keys raw a *
          residual raw (localUseRecordBasis v split tracks (selected raw) i a).2‖ ^ 2 else 0) = 1 := by
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans
    (nativeLocalUseCoeff_adaptive_total split tracks selected i π aux keys residual hResidual)
  cases h : decodeNativeUse split tracks π aux keys (useBankRawRecord raw) with
  | none => simp only [Option.isSome_none,Bool.false_eq_true,if_false,nativeLocalUseCoeff_reject split tracks
      (selected raw) i π aux keys raw _ h,zero_mul,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero]
  | some b => simp only [Option.isSome_some,if_true]

end QSampVerif.TriorthogonalCCZ
