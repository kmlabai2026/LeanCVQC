import Theorems.Lem_QSampVerif_RSPTagCheckedPorts
import Theorems.Lem_QSampVerif_RSPTagLiteralAverage

set_option autoImplicit false

namespace QSampVerif.HNTest

open scoped Classical

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

private abbrev TagPort := RSPTagVertex r × Fin 8
private abbrev CheckedIndex := Fin (Fintype.card (RSPCheckedTagEdge r S))
private abbrev UncheckedPort := {p : TagPort r // p ∉ Set.range (rspCheckedTagPort r S)}

private def pairedCoordinates (I A : Type*) : (I × Bool → A) ≃ (I → A × A) where
  toFun x i := (x (i,false),x (i,true))
  invFun x ib := bif ib.2 then (x ib.1).2 else (x ib.1).1
  left_inv x := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv x := by rfl

/-- Partition the actual independent private tag-label table into the
checked pair records and the fixed unchecked records. The ordering is
the verifier's original incidence chart, including repeated edges. -/
noncomputable def rspCheckedTagAssignments :
    (TagPort r → Axis × Bool) ≃ ((CheckedIndex r S → RSPTagPairLabel) × (UncheckedPort r S → Axis × Bool)) :=
  let port := rspCheckedTagPort r S
  let split := Equiv.piEquivPiSubtypeProd (fun p => p ∈ Set.range port) (fun _ => Axis × Bool)
  let range := Equiv.ofInjective port port.injective
  let checked := (Equiv.piCongrLeft (fun _ => Axis × Bool) range.symm).trans (pairedCoordinates _ _)
  split.trans (checked.prodCongr (Equiv.refl _))

theorem rspCheckedTagAssignments_pair (a : TagPort r → Axis × Bool) (i : CheckedIndex r S) :
    (rspCheckedTagAssignments r S a).1 i =
      (a (rspCheckedTagPort r S (i,false)),a (rspCheckedTagPort r S (i,true))) := by
  simp only [rspCheckedTagAssignments,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.piEquivPiSubtypeProd_apply,Prod.map_fst,pairedCoordinates,Equiv.coe_fn_mk]
  simp [Equiv.piCongrLeft_apply_eq_cast]

theorem rspCheckedTagAssignments_unchecked (a : TagPort r → Axis × Bool) (p : UncheckedPort r S) :
    (rspCheckedTagAssignments r S a).2 p = a p.val := rfl

/-- Independently average the measured private labels while holding all
other fresh tag labels fixed at their original ports. -/
theorem rspCheckedTagAssignments_sum {Y : Type*} [AddCommMonoid Y] (f : (TagPort r → Axis × Bool) → Y) :
    (∑ a, f a) =
      ∑ b : UncheckedPort r S → Axis × Bool, ∑ a : CheckedIndex r S → RSPTagPairLabel,
        f ((rspCheckedTagAssignments r S).symm (a,b)) := by
  rw [← Equiv.sum_comp (rspCheckedTagAssignments r S).symm f, Fintype.sum_prod_type, Finset.sum_comm]

end QSampVerif.HNTest
