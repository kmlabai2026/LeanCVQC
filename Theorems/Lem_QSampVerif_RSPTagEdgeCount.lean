import Theorems.Lem_QSampVerif_RSPTagSchedule
import Solutions.Sol_QSampVerif_lemma_3_15

set_option autoImplicit false

namespace QSampVerif.HNTest

open scoped Classical

variable (r : ℕ) [NeZero r]

/-- The original scheduled edges which retain both ideal source inputs. -/
abbrev RSPCheckedTagEdge (S : Finset (RSPTagVertex r)) :=
  {e : RSPTagEdge r // e.1 ∉ S ∧ rspTagForward r e.2 e.1 ∉ S}

/-- Every retained edge has its own pair of physical tag ports. -/
noncomputable def rspCheckedTagEdgeOrder (S : Finset (RSPTagVertex r)) :
    Fin (Fintype.card (RSPCheckedTagEdge r S)) ≃ RSPCheckedTagEdge r S :=
  (Fintype.equivFin _).symm

private theorem rspTagSchedule_eq_map :
    (mggGraph r).edges = (Finset.univ : Finset (RSPTagEdge r)).val.map
      (fun e => s(e.1, rspTagForward r e.2 e.1)) := by
  rw [rspTagSchedule_eq_mggGraph, ← Finset.univ_product_univ, Finset.product_val]
  change _ = Multiset.map _ (Multiset.product _ _)
  simp only [Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  congr 1

/-- Counts checked orientation disagreements using actual scheduled edges, so
parallel graph edges retain their multiplicity. -/
theorem rspCheckedTagEdge_disagreements (S : Finset (RSPTagVertex r)) (b : RSPTagVertex r → Bool) :
    (Finset.univ.filter fun i =>
      let e := ((rspCheckedTagEdgeOrder r S) i).val
      b e.1 ≠ b (rspTagForward r e.2 e.1)).card = (mggGraph r).disagreements S b := by
  classical
  let p (e : RSPTagEdge r) := e.1 ∉ S ∧ rspTagForward r e.2 e.1 ∉ S ∧ b e.1 ≠ b (rspTagForward r e.2 e.1)
  have hCount : (mggGraph r).disagreements S b = (Finset.univ.filter p).card := by
    unfold Multigraph.disagreements
    rw [rspTagSchedule_eq_map, Multiset.filter_map, Multiset.card_map]
    change (Finset.filter _ (Finset.univ : Finset (RSPTagEdge r))).card = _
    congr 1
    ext e
    simp [p, and_assoc, bne_iff_ne]
  rw [hCount]
  let E := rspCheckedTagEdgeOrder r S
  apply Finset.card_bij (fun i _ => (E i).val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E i).property.1,
      (E i).property.2, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact E.injective (Subtype.ext h)
  · intro e he
    have hp := (Finset.mem_filter.mp he).2
    let a : RSPCheckedTagEdge r S := ⟨e, hp.1, hp.2.1⟩
    refine ⟨E.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change b (E (E.symm a)).val.1 ≠
        b (rspTagForward r (E (E.symm a)).val.2 (E (E.symm a)).val.1)
      rw [Equiv.apply_symm_apply]
      exact hp.2.2
    · exact congrArg Subtype.val (E.apply_symm_apply a)

/-- The actual graph used by the tag verifier has the paper's expansion bound. -/
theorem rspTagGraph_expands : (mggGraph r).HasEdgeExpansion ((8-5*Real.sqrt 2)/2) := by
  intro A hA
  apply VerifiedMilestones.lemma_3_15
  simpa [Fintype.card_prod, ZMod.card, pow_two] using hA

/-- Each of the four forward maps contributes one source and one destination
incidence at a vertex, including both incidences when a loop occurs. -/
theorem rspTagGraph_degree (v : RSPTagVertex r) : (mggGraph r).degree v = 8 := by
  classical
  unfold Multigraph.degree
  rw [rspTagSchedule_eq_map, Multiset.map_map]
  change (∑ e : RSPTagEdge r,
      if s(e.1, rspTagForward r e.2 e.1) = s(v,v) then 2
      else if v ∈ s(e.1, rspTagForward r e.2 e.1) then 1 else 0) = 8
  have hCount (u w : RSPTagVertex r) :
      (if s(u,w) = s(v,v) then 2 else if v ∈ s(u,w) then 1 else 0) =
        (if u = v then 1 else 0) + (if w = v then 1 else 0) := by
    by_cases h₁ : u = v <;> by_cases h₂ : w = v <;>
      simp [eq_comm (a := v), h₁, h₂, Sym2.mem_iff]
  simp only [hCount, Finset.sum_add_distrib]
  have hLeft : (∑ u : RSPTagVertex r, ∑ _ : Fin 4, if u = v then (1 : ℕ) else 0) = 4 := by
    rw [Finset.sum_comm]
    simp
  have hRight : (∑ u : RSPTagVertex r, ∑ i : Fin 4,
      if rspTagForward r i u = v then (1 : ℕ) else 0) = 4 := by
    rw [Finset.sum_comm]
    have hOne (i : Fin 4) : (∑ u : RSPTagVertex r, if rspTagForward r i u = v then (1 : ℕ) else 0) = 1 := by
      rw [Equiv.sum_comp (rspTagForward r i) (fun u => if u = v then (1 : ℕ) else 0)]
      simp
    simp [hOne]
  have hOutgoing : (∑ e : RSPTagEdge r, if e.1 = v then (1 : ℕ) else 0) = 4 :=
    (Fintype.sum_prod_type _).trans hLeft
  have hIncoming : (∑ e : RSPTagEdge r, if rspTagForward r e.2 e.1 = v then (1 : ℕ) else 0) = 4 :=
    (Fintype.sum_prod_type _).trans hRight
  rw [hOutgoing, hIncoming]

end QSampVerif.HNTest
