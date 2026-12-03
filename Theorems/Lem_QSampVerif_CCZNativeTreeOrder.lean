import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

/-- Internal nodes of the public 14-ary tree. The first index is the
distance from the root; the second enumerates all words at that level. -/
abbrev CCZTreeNode (depth : ℕ) := Σ h : Fin depth, Fin (14^h.val)

/-- Append the next child digit to the original public tree address. -/
def CCZTreeNode.childPosition {depth : ℕ} (p : CCZTreeNode depth) : Fin 14 ↪ Fin (14^(p.1.val+1)) where
  toFun i := Fin.cast (pow_succ 14 p.1.val).symm (finProdFinEquiv (p.2,i))
  inj' _ _ e := congrArg Prod.snd (finProdFinEquiv.injective (Fin.cast_injective _ e))

theorem CCZTreeNode.childPosition_val {depth : ℕ} (p : CCZTreeNode depth) (i : Fin 14) :
    (p.childPosition i).val = p.2.val*14 + i.val := by
  change i.val + 14*p.2.val = p.2.val*14 + i.val
  omega

/-- The child's original node when it has an internal distillation block. -/
def CCZTreeNode.childNode {depth : ℕ} (p : CCZTreeNode depth) (i : Fin 14) (h : p.1.val+1 < depth) :
    CCZTreeNode depth := ⟨⟨p.1.val+1,h⟩,p.childPosition i⟩

/-- The child's original source position in the selected leaf bank when
there is no internal block at its level. -/
def CCZTreeNode.childLeaf {depth : ℕ} (p : CCZTreeNode depth) (i : Fin 14) (h : p.1.val+1 = depth) :
    Fin (14^depth) := Fin.cast (congrArg (14^·) h) (p.childPosition i)

theorem CCZTreeNode.childNode_injective {depth : ℕ} (p : CCZTreeNode depth) (h : p.1.val+1 < depth) :
    Function.Injective (fun i => p.childNode i h) := by
  intro i j e
  apply p.childPosition.injective
  apply Fin.ext
  exact congrArg (fun x : CCZTreeNode depth => x.2.val) e

theorem CCZTreeNode.childLeaf_injective {depth : ℕ} (p : CCZTreeNode depth) (h : p.1.val+1 = depth) :
    Function.Injective (fun i => p.childLeaf i h) := fun _ _ e => p.childPosition.injective (Fin.cast_injective _ e)

/-- Every nonroot word is the unique child of its truncated prefix. -/
def cczTreeChildLevel (h : ℕ) : Fin (14^h) × Fin 14 ≃ Fin (14^(h+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 14 h).symm)

theorem cczTreeChildLevel_apply {depth : ℕ} (p : CCZTreeNode depth) (i : Fin 14) :
    cczTreeChildLevel p.1.val (p.2,i) = p.childPosition i := rfl

private def cczTreeLevel {depth : ℕ} (h : Fin depth) : List (CCZTreeNode depth) :=
  (List.finRange (14^h.val)).map (fun i => ⟨h,i⟩)

/-- The literal bottom-up public schedule, processing nodes at the
same level in straight lexicographic order. -/
def cczTreeNodeOrder (depth : ℕ) : List (CCZTreeNode depth) :=
  (List.finRange depth).reverse.flatMap cczTreeLevel

private theorem cczTreeLevel_mem_height {depth : ℕ} {h : Fin depth} {p : CCZTreeNode depth}
    (hp : p ∈ cczTreeLevel h) : p.1 = h := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  rfl

theorem cczTreeNodeOrder_mem {depth : ℕ} (p : CCZTreeNode depth) : p ∈ cczTreeNodeOrder depth := by
  obtain ⟨h,i⟩ := p
  exact List.mem_flatMap.mpr ⟨h,List.mem_reverse.mpr (List.mem_finRange h),
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

theorem cczTreeNodeOrder_nodup (depth : ℕ) : (cczTreeNodeOrder depth).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun h _ => (List.nodup_finRange _).map ?_,?_⟩
  · intro i j e
    apply Fin.ext
    exact congrArg (fun x : CCZTreeNode depth => x.2.val) e
  · apply (List.nodup_finRange depth).reverse.imp
    intro a b h p ha hb
    exact h ((cczTreeLevel_mem_height hb).symm.trans (cczTreeLevel_mem_height ha))

/-- No node is processed before a deeper node in this physical schedule.
In particular every internal child has been processed when its parent
consumes the retained ciphertext. -/
theorem cczTreeNodeOrder_bottomUp (depth : ℕ) :
    (cczTreeNodeOrder depth).Pairwise (fun a b => b.1 ≤ a.1) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro h _
    unfold cczTreeLevel
    apply List.pairwise_map.mpr
    exact List.pairwise_of_forall (fun _ _ => le_rfl)
  · apply ((List.pairwise_lt_finRange depth).reverse).imp
    intro a b h x hx y hy
    rw [cczTreeLevel_mem_height hx,cczTreeLevel_mem_height hy]
    exact h.le

private theorem cczTreeNodeOrder_length_sum (depth : ℕ) :
    (cczTreeNodeOrder depth).length = ∑ i : Fin depth, 14^i.val := by
  simp only [cczTreeNodeOrder,List.length_flatMap,cczTreeLevel,List.length_map,List.length_finRange,List.map_reverse,
    List.sum_reverse]
  rw [← List.ofFn_eq_map,List.sum_ofFn]

theorem cczTreeNodeOrder_nodes (depth : ℕ) : 13 * (cczTreeNodeOrder depth).length + 1 = 14^depth := by
  rw [cczTreeNodeOrder_length_sum]
  induction depth with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc,pow_succ]
    change 13 * ((∑ i : Fin d, 14^i.val) + 14^d) + 1 = 14^d * 14
    omega

/-- Exact public block budget from Section 10, including depth zero. -/
theorem cczTreeNodeOrder_length (depth : ℕ) :
    (cczTreeNodeOrder depth).length = (14^depth-1)/13 := by
  have h := cczTreeNodeOrder_nodes depth
  omega

theorem cczTreeNode_card (depth : ℕ) : Fintype.card (CCZTreeNode depth) = (14^depth-1)/13 := by
  rw [← cczTreeNodeOrder_length depth,cczTreeNodeOrder_length_sum,Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- The unique original public root at positive depth. -/
def cczTreeRoot {depth : ℕ} (h : 0 < depth) : CCZTreeNode depth := ⟨⟨0,h⟩,0⟩

end QSampVerif.TriorthogonalCCZ
