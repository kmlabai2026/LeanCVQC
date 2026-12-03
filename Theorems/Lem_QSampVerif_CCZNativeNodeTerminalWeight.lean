import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeMass
import Theorems.Lem_QSampVerif_CCZNativeTreeNodeFactor

set_option autoImplicit false
set_option maxRecDepth 10200
set_option maxHeartbeats 4000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

/-- The independent final packets outside the selected authenticated
magic triple contribute their normalized column at the exact final keys. -/
def nativeTerminalWorkColumn {v : ℕ} (π : Equiv.Perm (Positions v)) (final : RegisterKeys v 42)
    (rest : (OutsideSelection firstCandidateAddress → Report v) → ℂ)
    (work : RegisterBasis v 42) : ℂ :=
  let parts := selectedRegister firstCandidateAddress (Report v) work
  authenticatedMagicColumn π (final ∘ firstCandidateAddress) parts.1 * rest parts.2

theorem nativeTerminalWorkColumn_weight {v : ℕ} (π : Equiv.Perm (Positions v)) (final : RegisterKeys v 42)
    (rest : (OutsideSelection firstCandidateAddress → Report v) → ℂ)
    (hRest : ∑ s, ‖rest s‖ ^ 2 = 1) :
    ∑ work, ‖nativeTerminalWorkColumn π final rest work‖ ^ 2 = 1 := by
  let a := authenticatedMagicColumn π (final ∘ firstCandidateAddress)
  let f (p : RegisterBasis v 3 × (OutsideSelection firstCandidateAddress → Report v)) := ‖a p.1 * rest p.2‖^2
  change (∑ work, f (selectedRegister firstCandidateAddress (Report v) work)) = 1
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  simp only [f,norm_mul,mul_pow,← Finset.mul_sum,hRest,mul_one]
  exact authenticatedMagicColumn_weight π (final ∘ firstCandidateAddress)

noncomputable instance nativeTerminalUseFieldsFintype (v : ℕ) :
    Fintype ((UseBankReports v × (Fin 3 → Fin 2 → Report v)) × (Fin 3 → GadgetMemberEndpoint 2 → Report v)) := by
  letI : Fintype (Fin 3 → GadgetMemberEndpoint 2 → Report v) := Pi.instFintype
  letI : Fintype (UseBankReports v × (Fin 3 → Fin 2 → Report v)) := instFintypeProd _ _
  exact instFintypeProd _ _

/-- Exact carried gain on one invocation's original measured, lower
and inactive packet words. -/
def nativeTerminalUseGain {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (pads : OriginalUsePads v) (raw : UseBankReports v)
    (inactive : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (z : (UseBankReports v × (Fin 3 → Fin 2 → Report v)) × (Fin 3 → GadgetMemberEndpoint 2 → Report v)) : ℂ :=
  if z.1.1 = raw then
    nativeAcceptedCoeff split tr π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord raw) z.1.2 *
      inactive z.2
  else 0

theorem nativeTerminalUseGain_weight {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (pads : OriginalUsePads v) (raw : UseBankReports v)
    (inactive : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hInactive : ∑ a, ‖inactive a‖^2 = 1) :
    ∑ z, ‖nativeTerminalUseGain split tr π pads raw inactive z‖^2 =
      ∑ lower, ‖nativeAcceptedCoeff split tr π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord raw) lower‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single raw]
  · unfold nativeTerminalUseGain
    simp only [if_true,norm_mul,mul_pow,← Finset.mul_sum,hInactive,mul_one]
  · intro y _ hy
    unfold nativeTerminalUseGain
    simp only [if_neg hy,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
  · simp

/-- Product Born rule on a rectangular chart of all original packet
registers, retaining the original outside amplitude as a final factor. -/
theorem nativeNodeTerminalProduct_weight {X U T W : Type*} [Fintype X] [Fintype U] [Fintype T] [Fintype W]
    (chart : X ≃ ((Fin 14 → U) × T) × W) (useGain : Fin 14 → U → ℂ)
    (tail : T → ℂ) (outside : W → ℂ) :
    (∑ x, ‖(∏ i, useGain i ((chart x).1.1 i)) * tail (chart x).1.2 * outside (chart x).2‖ ^ 2) =
      (∏ i, ∑ u, ‖useGain i u‖ ^ 2) * (∑ t, ‖tail t‖ ^ 2) * ∑ w, ‖outside w‖ ^ 2 := by
  let mass (p : ((Fin 14 → U) × T) × W) :=
    ‖(∏ i, useGain i (p.1.1 i)) * tail p.1.2 * outside p.2‖ ^ 2
  change (∑ x, mass (chart x)) = _
  rw [Equiv.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  unfold mass
  simp only [norm_mul,mul_pow,norm_prod,← Finset.prod_pow,← Finset.mul_sum,← Finset.sum_mul]
  have h := (Fintype.prod_sum (fun i (u : U) => ‖useGain i u‖ ^ 2)).symm
  exact congrArg (fun a => a * (∑ t, ‖tail t‖ ^ 2) * ∑ w, ‖outside w‖ ^ 2) h

end
end QSampVerif.TriorthogonalCCZ
