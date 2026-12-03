import Theorems.Lem_QSampVerif_CCZNativeLocalTerminalRecord

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 1024

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZInjection Distillation
open scoped BigOperators Classical

private abbrev FullBank (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)
private abbrev LowerBank (v : ℕ) := Fin 3 → Fin 2 → Report v
private abbrev InactiveBank (v : ℕ) := Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev RawBank (v : ℕ) := CCZGlobalPreparationLayout.UseBankReports v

/-- The Born weight of an original strict raw fiber is the discarded
coefficient weight times its independent retained amplitude weight. The
working outputs and inactive resources may still be entangled with the
reference in that retained amplitude. -/
theorem localTerminalUseBranch_mass {Ref : Type*} [Fintype Ref] {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : RawBank v) (coeff : LowerBank v → ℂ)
    (residual : RegisterBasis v 3 → InactiveBank v → Ref → ℂ) :
    let basis := localTerminalUseBasis v split tracks selected i
    (∑ a : FullBank v, ∑ r : Ref,
      if (basis a).1.1 = raw then ‖coeff (basis a).1.2 * residual (basis a).2.1 (basis a).2.2 r‖ ^ 2 else 0) =
        (∑ down, ‖coeff down‖ ^ 2) * (∑ work, ∑ extra, ∑ r, ‖residual work extra r‖ ^ 2) := by
  intro basis
  rw [← Equiv.sum_comp basis.symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single raw]
  · simp only [if_true,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  · intro r _ h
    simp only [if_neg h,Finset.sum_const_zero]
  · simp

/-- Tracing the original raw, lower and inactive coordinates preserves
every coherent entry on the working register and its reference. The only
weight from the discarded lower packets is the exact strict coefficient. -/
theorem localTerminalUseBranch_trace {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : RawBank v) (coeff : LowerBank v → ℂ)
    (residual : RegisterBasis v 3 → InactiveBank v → Ref → ℂ)
    (a b : RegisterBasis v 3) (r t : Ref) :
    let basis := localTerminalUseBasis v split tracks selected i
    let branch (x : FullBank v) (w : Ref) :=
      if (basis x).1.1 = raw then coeff (basis x).1.2 * residual (basis x).2.1 (basis x).2.2 w else 0
    (∑ measured : RawBank v, ∑ down : LowerBank v, ∑ extra : InactiveBank v,
      branch (basis.symm ((measured,down),(a,extra))) r *
        star (branch (basis.symm ((measured,down),(b,extra))) t)) =
      ((∑ down, ‖coeff down‖ ^ 2 : ℝ) : ℂ) *
        (∑ extra, residual a extra r * star (residual b extra t)) := by
  intro basis branch
  simp only [branch,Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single raw]
  · simp only [if_true,star_mul]
    have hCoeff (z : LowerBank v) : coeff z * star (coeff z) = ((‖coeff z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.sq_norm]
      exact Complex.mul_conj _
    have h (down : LowerBank v) (extra : InactiveBank v) :
        coeff down * residual a extra r * (star (residual b extra t) * star (coeff down)) =
          ((‖coeff down‖ ^ 2 : ℝ) : ℂ) * (residual a extra r * star (residual b extra t)) := by
      rw [← hCoeff]
      ring
    simp only [h,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  · intro w _ hw
    simp only [if_neg hw,zero_mul,Finset.sum_const_zero]
  · simp

private theorem nativeAcceptedCoeff_originalFiber_weight {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (key : NativeUseKeys v) (replies : Reports) :
    (∑ raw : RawBank v,
      if (decodeNativeUse split tracks π aux key (useBankRawRecord raw)).any (fun b => decide (b.2.2 = replies)) then
        ∑ down : LowerBank v, ‖nativeAcceptedCoeff split tracks π aux key (useBankRawRecord raw) down‖ ^ 2 else 0) = (1/8 : ℝ) := by
  let mass (raw : UseRawRecord v) := if (decodeNativeUse split tracks π aux key raw).any (fun b => decide (b.2.2 = replies)) then
    ∑ down : LowerBank v, ‖nativeAcceptedCoeff split tracks π aux key raw down‖ ^ 2 else 0
  trans ∑ raw, mass raw
  · exact Equiv.sum_comp (useBankRawRecordEquiv v) mass
  · unfold mass
    rw [← nativeAcceptedCoeff_fiber_weight split tracks π aux key replies]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro raw _
    split <;> simp [*]

/-- Adaptive selection of the original resource member at each decoded
control does not change the retained Born mass. This sums the original
raw reports, lower outputs and all reference coordinates exactly once. -/
theorem localTerminalUse_adaptive_mass {Ref : Type*} [Fintype Ref] {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (i : Fin 14)
    (selected : Reports → Fin 3 → Bool) (aux : Reports → UseAuxiliaryPads (Pad (Positions v)))
    (key : Reports → NativeUseKeys v)
    (residual : Reports → RawBank v → RegisterBasis v 3 → InactiveBank v → Ref → ℂ) (mass : ℝ) :
    let accepts (replies : Reports) (raw : RawBank v) :=
      (decodeNativeUse split tracks π (aux replies) (key replies) (useBankRawRecord raw)).any (fun b => decide (b.2.2 = replies))
    let coeff (replies : Reports) (raw : RawBank v) := nativeAcceptedCoeff split tracks π (aux replies) (key replies) (useBankRawRecord raw)
    (∀ replies raw, accepts replies raw → (∑ work, ∑ extra, ∑ r, ‖residual replies raw work extra r‖ ^ 2) = mass) →
    (∑ replies : Reports, ∑ raw : RawBank v, if accepts replies raw then
      let basis := localTerminalUseBasis v split tracks (selected replies) i
      ∑ a : FullBank v, ∑ r : Ref,
        if (basis a).1.1 = raw then ‖coeff replies raw (basis a).1.2 * residual replies raw (basis a).2.1 (basis a).2.2 r‖ ^ 2 else 0
      else 0) = mass := by
  intro accepts coeff hMass
  have hFiber (replies : Reports) :
      (∑ raw : RawBank v, if accepts replies raw then
        let basis := localTerminalUseBasis v split tracks (selected replies) i
        ∑ a : FullBank v, ∑ r : Ref,
          if (basis a).1.1 = raw then ‖coeff replies raw (basis a).1.2 * residual replies raw (basis a).2.1 (basis a).2.2 r‖ ^ 2 else 0
        else 0) = (1/8 : ℝ)*mass := by
    rw [← nativeAcceptedCoeff_originalFiber_weight split tracks π (aux replies) (key replies) replies,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro raw _
    by_cases h : accepts replies raw
    · rw [if_pos h]
      have he := localTerminalUseBranch_mass split tracks (selected replies) i raw (coeff replies raw) (residual replies raw)
      rw [hMass replies raw h] at he
      exact he.trans (by simp [accepts,coeff,h])
    · rw [if_neg h]
      simp only [accepts,if_neg h,zero_mul]
  simp only [hFiber,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

end QSampVerif.TriorthogonalCCZ
