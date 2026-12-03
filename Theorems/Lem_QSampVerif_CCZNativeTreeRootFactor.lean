import Theorems.Lem_QSampVerif_CCZNativeTreeReplay

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 2550000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

private theorem every_leaf_has_parent {depth : ℕ} (h : 0 < depth) (leaf : Fin (14^depth)) :
    ∃ (n : CCZTreeNode depth) (i : Fin 14), n.childSource i = Sum.inl leaf := by
  let level := depth-1
  have hLevel : level+1 = depth := by omega
  let atLevel := Fin.cast (congrArg (14^·) hLevel.symm) leaf
  let slot := (cczTreeChildLevel level).symm atLevel
  let n : CCZTreeNode depth := ⟨⟨level,by omega⟩,slot.1⟩
  refine ⟨n,slot.2,?_⟩
  have hlt : ¬ n.1.val+1 < depth := by simp only [n,hLevel,Nat.lt_irrefl,not_false_eq_true]
  unfold CCZTreeNode.childSource
  rw [dif_neg hlt]
  apply congrArg Sum.inl
  apply Fin.ext
  change (n.childPosition slot.2).val = leaf.val
  exact congrArg Fin.val ((cczTreeChildLevel level).apply_symm_apply atLevel)

private theorem every_internal_has_parent {depth : ℕ} (p : CCZTreeNode depth) (h : 0 < p.1.val) :
    ∃ (n : CCZTreeNode depth) (i : Fin 14), n.childSource i = Sum.inr p := by
  let level := p.1.val-1
  have hLevel : level+1 = p.1.val := by omega
  let atLevel := Fin.cast (congrArg (14^·) hLevel.symm) p.2
  let slot := (cczTreeChildLevel level).symm atLevel
  let n : CCZTreeNode depth := ⟨⟨level,by have := p.1.isLt; omega⟩,slot.1⟩
  refine ⟨n,slot.2,?_⟩
  have hlt : n.1.val+1 < depth := by exact hLevel ▸ p.1.isLt
  unfold CCZTreeNode.childSource
  rw [dif_pos hlt]
  apply congrArg Sum.inr
  apply CCZTreeNode.eq_of_level_position hLevel
  exact congrArg Fin.val ((cczTreeChildLevel level).apply_symm_apply atLevel)

/-- At positive depth exactly one magic origin remains after the literal
public schedule, namely the original retained address of the root. -/
theorem cczLiveSources_root {depth : ℕ} (h : 0 < depth) :
    cczLiveSources (cczTreeNodeOrder depth) = {Sum.inr (cczTreeRoot h)} := by
  ext s
  rw [mem_cczLiveSources,Finset.mem_singleton]
  constructor
  · rintro ⟨_,hn⟩
    rcases s with l | p
    · obtain ⟨n,i,he⟩ := every_leaf_has_parent h l
      exact (hn n (cczTreeNodeOrder_mem n) (CCZTreeNode.mem_childSources.mpr ⟨i,he⟩)).elim
    · by_cases hp : 0 < p.1.val
      · obtain ⟨n,i,he⟩ := every_internal_has_parent p hp
        exact (hn n (cczTreeNodeOrder_mem n) (CCZTreeNode.mem_childSources.mpr ⟨i,he⟩)).elim
      · apply congrArg Sum.inr
        have he : p.1.val = 0 := by omega
        have hb : p.2.val < 1 := calc
          p.2.val < 14^p.1.val := p.2.isLt
          _ = 1 := by rw [he,pow_zero]
        exact CCZTreeNode.eq_of_level_position he (by change p.2.val = 0; omega)
  · intro he
    subst s
    refine ⟨cczTreeNodeOrder_mem _,?_⟩
    intro p _ hp
    obtain ⟨i,hi⟩ := CCZTreeNode.mem_childSources.mp hp
    have ht := CCZTreeNode.childInternal_level hi
    change 0 = p.1.val+1 at ht
    omega

/-- With zero distillation levels the sole selected source bypasses the
native tree and remains on its original leaf packet addresses. -/
theorem cczLiveSources_depth_zero :
    cczLiveSources (cczTreeNodeOrder 0) = {Sum.inl (0 : Fin (14^0))} := by
  ext s
  rcases s with i | p
  · have he : i = 0 := by
      apply Fin.ext
      have hi : i.val < 1 := i.isLt
      change i.val = 0
      omega
    subst i
    rw [mem_cczLiveSources,Finset.mem_singleton]
    exact ⟨fun _ => rfl,fun _ => ⟨trivial,fun n _ => Fin.elim0 n.1⟩⟩
  · exact Fin.elim0 p.1

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v))
variable (R : ∀ node, HonestPlacedNodeReplay (v:=v) node member split tr π)
variable (leafKeys : Fin (14^depth) → RegisterKeys v 3)

/-- Closing a strict honest Section 10 transcript gives the physical
authenticated root column on the actual retained addresses, with the full
retired history and unacted-on external state as separate factors. -/
theorem honestTreePrefix_root_factor (h : 0 < depth) (external : QState ambient) (hExternal : P.TreeExternal member external)
    (hKeys : ∀ n i, childInitialKeys n member split tr π (R n) i =
      treeSourceKeys member split tr π R leafKeys (n.childSource i)) :
    let order := cczTreeNodeOrder depth
    let initial := P.treeFrontierState member split tr π R leafKeys [] order (fun _ => 1) external
    ∃ ρ, P.TreeResidueSupported member order ρ ∧
      P.honestTreePrefix member split tr π R order.length initial =
        fun x => P.honestNodeKeptColumn (cczTreeRoot h) member split tr π (R (cczTreeRoot h)) x * (ρ x * external x) := by
  intro order initial
  have result := P.honestTreePrefix_frontier member split tr π R leafKeys external hExternal hKeys order.length le_rfl
  dsimp only at result
  change ∃ ρ, P.TreeResidueSupported member (order.take order.length) ρ ∧
    P.honestTreePrefix member split tr π R order.length initial =
      P.treeFrontierState member split tr π R leafKeys (order.take order.length) (order.drop order.length) ρ external at result
  rw [List.take_length,List.drop_length] at result
  obtain ⟨ρ,hρ,hr⟩ := result
  refine ⟨ρ,hρ,hr.trans ?_⟩
  funext x
  unfold treeFrontierState treeLiveAmplitude
  change (∏ s ∈ cczLiveSources (cczTreeNodeOrder depth), P.treeSourceColumn member split tr π R leafKeys s x) *
    (1 * (ρ x * external x)) = _
  rw [cczLiveSources_root h,Finset.prod_singleton,one_mul]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
