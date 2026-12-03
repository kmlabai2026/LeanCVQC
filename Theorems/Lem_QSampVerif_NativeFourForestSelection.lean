import Theorems.Lem_QSampVerif_NativeFourForestLeaf

set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2300000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary
open scoped Classical

noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J] {copies width : J → ℕ} {ambient : ℕ}

/-- Selected live leaves are specified by their original job and copy,
before the within-leaf physical row is chosen. -/
def forestSelectedWires (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (select : (Σ j, Fin (copies j)) → Prop) : Set (Fin ambient) :=
  {w | ∃ a : (Σ j, Fin (copies j) × Fin (width j)), select ⟨a.1,a.2.1⟩ ∧ place a = w}

def forestColumn (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (columns : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ)
    (a : Σ j, Fin (copies j)) (x : Qubits ambient) : ℂ :=
  columns a.1 a.2 ((bitsEquiv (width a.1)).symm (fun q => x (place ⟨a.1,(a.2,q)⟩)))

def forestSelectedProduct (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (select : (Σ j, Fin (copies j)) → Prop)
    (columns : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ) : QState ambient :=
  fun x => ∏ a ∈ Finset.univ.filter select, forestColumn place columns a x

def SupportedAwayFrom (W : Set (Fin ambient)) (f : QState ambient) : Prop :=
  ∀ x y, (∀ j, j ∉ W → x j = y j) → f x = f y

/-- Typed resource factors on a selected subset of the original leaves
can be removed from the forest exactly. Their scalar branch weights and
all retired wires form a residual that is independent of those selected
wires. The reference may retain arbitrary correlations among the rest. -/
theorem fourForestState_select (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (select : (Σ j, Fin (copies j)) → Prop)
    (columns chosen : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ)
    (scale : (Σ j, Fin (copies j)) → ℂ)
    (hSelected : ∀ a, select a → columns a.1 a.2 = scale a • chosen a.1 a.2) :
    ∃ residual : QState ambient, SupportedAwayFrom (forestSelectedWires place select) residual ∧
      ∀ x, fourForestState place columns ref x = forestSelectedProduct place select chosen x * residual x := by
  let S := Finset.univ.filter select
  let rest := fun x : Qubits ambient => (∏ a ∈ Finset.univ.filter fun b => ¬select b, forestColumn place columns a x) *
    ref (fun j => x j.val)
  let residual := fun x : Qubits ambient => (∏ a ∈ S, scale a) * rest x
  refine ⟨residual,?_,?_⟩
  · intro x y h
    change (∏ a ∈ S, scale a) * rest x = (∏ a ∈ S, scale a) * rest y
    apply congrArg ((∏ a ∈ S, scale a) * ·)
    unfold rest
    congr 1
    · apply Finset.prod_congr rfl
      intro a ha
      change columns a.1 a.2 _ = columns a.1 a.2 _
      apply congrArg (columns a.1 a.2)
      apply congrArg (bitsEquiv (width a.1)).symm
      funext q
      apply h
      rintro ⟨other,ho,he⟩
      have hp := place.injective he
      subst other
      exact (Finset.mem_filter.mp ha).2 ho
    · apply congrArg ref
      funext j
      apply h
      rintro ⟨a,_,ha⟩
      exact j.property ⟨a,ha⟩
  · intro x
    change (∏ j, ∏ l, forestColumn place columns ⟨j,l⟩ x) * ref (fun i => x i.val) = _
    rw [← Fintype.prod_sigma (fun a => forestColumn place columns a x)]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ select (fun a => forestColumn place columns a x)]
    have hProd : (∏ a ∈ S, forestColumn place columns a x) =
        ∏ a ∈ S, scale a * forestColumn place chosen a x := by
      apply Finset.prod_congr rfl
      intro a ha
      unfold forestColumn
      rw [hSelected a (Finset.mem_filter.mp ha).2,Pi.smul_apply,smul_eq_mul]
    change ((∏ a ∈ S, forestColumn place columns a x) * _) * _ = _
    rw [hProd,Finset.prod_mul_distrib]
    unfold forestSelectedProduct residual rest S
    ac_rfl

end

end QSampVerif.Distillation
