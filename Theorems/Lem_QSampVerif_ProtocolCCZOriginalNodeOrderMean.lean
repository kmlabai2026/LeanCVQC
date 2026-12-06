import Theorems.Lem_QSampVerif_ProtocolCCZPublicCommands

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

private abbrev Order := Fin 14 → Fin 3 → Bool
private abbrev UseLabels := Fin 14 → UseDecodedRecord

/-- For fixed original decoded use reports, the actual ordered member
choices are a permutation of the independent original control bits. -/
def originalNodeSelectedOrderEquiv (b : UseLabels) : Equiv.Perm Order where
  toFun o i := orderedNativeUseMembers (useDecodedBit (b i).2.2) (o i)
  invFun u i := orderedNativeUseMembers (useDecodedBit (b i).2.2) (u i)
  left_inv o := by
    funext i g
    change xor (useDecodedBit (b i).2.2 g) (xor (useDecodedBit (b i).2.2 g) (o i g)) = o i g
    cases useDecodedBit (b i).2.2 g <;> cases o i g <;> rfl
  right_inv u := by
    funext i g
    change xor (useDecodedBit (b i).2.2 g) (xor (useDecodedBit (b i).2.2 g) (u i g)) = u i g
    cases useDecodedBit (b i).2.2 g <;> cases u i g <;> rfl

theorem originalNodeSelectedOrderEquiv_match (b : UseLabels) (u : Order) :
    ∀ i, u i = orderedNativeUseMembers (useDecodedBit (b i).2.2) ((originalNodeSelectedOrderEquiv b).symm u i) := by
  intro i
  exact congrFun ((originalNodeSelectedOrderEquiv b).apply_symm_apply u).symm i

private theorem originalNodeSelectedOrder_sum {B Y : Type*} [Fintype B] [AddCommMonoid Y]
    (labels : B → UseLabels) (read : Order → B → Order → Y) :
    (∑ o : Order, ∑ u : Order, ∑ b : B,
      (if ∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read u b o else 0)) =
      ∑ u : Order, ∑ b : B, read u b ((originalNodeSelectedOrderEquiv (labels b)).symm u) := by
  let E (b : B) := originalNodeSelectedOrderEquiv (labels b)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hCheck (o : Order) : (∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i)) ↔ o = (E b).symm u := by
    constructor
    · intro h
      exact (E b).eq_symm_apply.mpr (funext h).symm
    · rintro rfl
      exact originalNodeSelectedOrderEquiv_match (labels b) u
  simp only [hCheck]
  exact (Finset.sum_eq_single_of_mem ((E b).symm u) (Finset.mem_univ _)
    (f := fun o => if o = (E b).symm u then read u b o else 0)
    (fun o _ ho => if_neg ho)).trans (if_pos rfl)

/-- Keep the physical selection in the outer index and substitute the
unique compatible original order in every decoded refinement. Any
inherited weights may depend on that original private order. -/
theorem originalNodeSelectedOrder_average {B Y : Type*} [Fintype B] [AddCommMonoid Y] [Module ℂ Y]
    (labels : B → UseLabels) (read : Order → B → Order → Y) :
    (Fintype.card Order : ℂ)⁻¹ • ∑ o : Order, ∑ u : Order, ∑ b : B,
      (if ∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read u b o else 0) =
      (Fintype.card Order : ℂ)⁻¹ • ∑ u : Order, ∑ b : B, read u b ((originalNodeSelectedOrderEquiv (labels b)).symm u) :=
  congrArg ((_ : ℂ) • ·) (originalNodeSelectedOrder_sum labels read)

/-- A bound independent of the current private order is charged at the
uniform rate for each actual public member choice. -/
theorem originalNodeSelectedOrder_mean_le {B : Type*} [Fintype B] (labels : B → UseLabels)
    (read : Order → B → Order → ℝ) (charge : Order → B → ℝ)
    (hCharge : ∀ u b o, read u b o ≤ charge u b) :
    (Fintype.card Order : ℝ)⁻¹ * (∑ o : Order, ∑ u : Order, ∑ b : B,
      if ∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read u b o else 0) ≤
      (Fintype.card Order : ℝ)⁻¹ * ∑ u : Order, ∑ b : B, charge u b := by
  rw [originalNodeSelectedOrder_sum labels read]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun b _ => hCharge u b _

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
