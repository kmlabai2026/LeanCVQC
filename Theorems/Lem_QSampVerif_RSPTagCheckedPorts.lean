import Theorems.Lem_QSampVerif_RSPTagEdgeCount
import Theorems.Lem_QSampVerif_TagComposition

set_option autoImplicit false

namespace QSampVerif.HNTest

open scoped Classical

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

/-- The checked subset uses the exact original physical incidence locations.
Its complement includes both the unchecked ideal tags and all defect tags. -/
noncomputable def rspCheckedTagPort :
    (Fin (Fintype.card (RSPCheckedTagEdge r S)) × Bool) ↪ (RSPTagVertex r × Fin 8) where
  toFun p := rspTagPort r (((rspCheckedTagEdgeOrder r S) p.1).val, p.2)
  inj' := by
    intro p q h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((rspTagPort r).injective h)
    exact Prod.ext ((rspCheckedTagEdgeOrder r S).injective (Subtype.ext h₁)) h₂

private def pairedTagBits {N : ℕ} : (Fin N × Bool → Bool) ≃ (Fin N → Bool × Bool) where
  toFun u k := (u (k,false), u (k,true))
  invFun u p := bif p.2 then (u p.1).2 else (u p.1).1
  left_inv u := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv u := by rfl

/-- The physical assignment on each original tag port, partitioned into the
checked pairs with their original endpoints and the untouched tag reference. -/
noncomputable def rspCheckedTagBasis : (RSPTagVertex r × Fin 8 → Bool) ≃
    TagPairs (Fintype.card (RSPCheckedTagEdge r S)) ×
      ({p : RSPTagVertex r × Fin 8 // p ∉ Set.range (rspCheckedTagPort r S)} → Bool) :=
  let port := rspCheckedTagPort r S
  let split := Equiv.piEquivPiSubtypeProd (fun p => p ∈ Set.range port) (fun _ => Bool)
  let range := Equiv.ofInjective port port.injective
  let checked := (Equiv.piCongrLeft (fun _ => Bool) range.symm).trans
    (pairedTagBits.trans (tagPairsCoordinates _).symm)
  split.trans (checked.prodCongr (Equiv.refl _))

/-- No physical port changes, including ports of parallel edges and loops. -/
theorem rspCheckedTagBasis_at (u : RSPTagVertex r × Fin 8 → Bool)
    (i : Fin (Fintype.card (RSPCheckedTagEdge r S))) :
    tagPairsCoordinates (Fintype.card (RSPCheckedTagEdge r S)) (rspCheckedTagBasis r S u).1 i =
      (u (rspCheckedTagPort r S (i,false)), u (rspCheckedTagPort r S (i,true))) := by
  simp only [rspCheckedTagBasis, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.piEquivPiSubtypeProd_apply, Prod.map_fst, Equiv.apply_symm_apply]
  simp [pairedTagBits, Equiv.piCongrLeft_apply_eq_cast]

theorem rspCheckedTagBasis_rest (u : RSPTagVertex r × Fin 8 → Bool)
    (p : {p : RSPTagVertex r × Fin 8 // p ∉ Set.range (rspCheckedTagPort r S)}) :
    (rspCheckedTagBasis r S u).2 p = u p.val := rfl

end QSampVerif.HNTest
