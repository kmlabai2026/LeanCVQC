import Theorems.Lem_QSampVerif_ProtocolTargetFutureFactors

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

noncomputable section

/-- The resource factors for precisely the original target jobs whose
compiled instructions have yet to run. -/
def targetRemainingResources {gates ambient : ℕ} (resource : Fin gates → QState ambient)
    (next : ℕ) : QState ambient :=
  fun x => ∏ g ∈ Finset.univ.filter (fun g : Fin gates => next ≤ g.val), resource g x

theorem targetRemainingResources_end {gates ambient : ℕ} (resource : Fin gates → QState ambient) :
    targetRemainingResources resource gates = 1 := by
  funext x
  have hEmpty : Finset.univ.filter (fun g : Fin gates => gates ≤ g.val) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro g h
    exact (Nat.not_le_of_lt g.isLt) (Finset.mem_filter.mp h).2
  simp only [targetRemainingResources,hEmpty,Finset.prod_empty,Pi.one_apply]

/-- The bundle scheduled at a native gate boundary splits from all later
bundles in its original order. -/
theorem targetRemainingResources_succ {gates ambient : ℕ} (resource : Fin gates → QState ambient)
    (i : Fin gates) (x : Qubits ambient) :
    targetRemainingResources resource i.val x = resource i x * targetRemainingResources resource (i.val+1) x := by
  unfold targetRemainingResources
  suffices h : Finset.univ.filter (fun g : Fin gates => i.val ≤ g.val) =
      insert i (Finset.univ.filter (fun g : Fin gates => i.val+1 ≤ g.val)) by
    rw [h,Finset.prod_insert]
    intro hMem
    exact (Nat.not_succ_le_self i.val) (Finset.mem_filter.mp hMem).2
  ext g
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · intro h
    by_cases he : g = i
    · exact Or.inl he
    · exact Or.inr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h (fun hEq => he (Fin.ext hEq.symm))))
  · rintro (rfl | h)
    · exact le_rfl
    · omega

/-- If each remaining original resource depends only on physical wires
outside a gate's active bank, their full product has the same support. -/
theorem targetRemainingResources_off {gates ambient : ℕ} {A : Type*}
    (resource : Fin gates → QState ambient) (first : ℕ) (place : A ↪ Fin ambient)
    (hResource : ∀ (g : Fin gates), first ≤ g.val →
      ∀ x y : Qubits ambient, (∀ j ∉ Set.range place, x j = y j) → resource g x = resource g y)
    (x y : Qubits ambient) (hAgree : ∀ j ∉ Set.range place, x j = y j) :
    targetRemainingResources resource first x = targetRemainingResources resource first y := by
  unfold targetRemainingResources
  exact Finset.prod_congr rfl (fun g hg => hResource g (Finset.mem_filter.mp hg).2 x y hAgree)

end

end QSampVerif
