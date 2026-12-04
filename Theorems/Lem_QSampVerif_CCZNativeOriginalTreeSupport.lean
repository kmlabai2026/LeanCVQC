import Theorems.Lem_QSampVerif_CCZNativeTreeLiveSources

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

namespace QSampVerif.TriorthogonalCCZ

open scoped Classical

/-- The original child's flag follows the very same source address
used for the retained packet input of one native invocation. -/
def originalCCZChildFault {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (p : CCZTreeNode depth) (i : Fin 14) : Bool :=
  Sum.elim leaf node (p.childSource i)

private def originalCCZLevelFault {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (level : ℕ) (hle : level ≤ depth) (a : Fin (14^level)) : Bool :=
  if h : level < depth then node ⟨⟨level,h⟩,a⟩
  else leaf (Fin.cast (congrArg (14^·) (by omega : level = depth)) a)

private theorem originalCCZLevelFault_child {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (level : ℕ) (h : level < depth)
    (a : Fin (14^level)) (i : Fin 14) :
    originalCCZLevelFault leaf node (level+1) (by omega) (cczTreeChildLevel level (a,i)) =
      originalCCZChildFault leaf node ⟨⟨level,h⟩,a⟩ i := by
  unfold originalCCZLevelFault originalCCZChildFault CCZTreeNode.childSource
  by_cases hc : level+1 < depth
  · rw [dif_pos hc]
    simp only [dif_pos hc,Sum.elim_inr]
    rfl
  · rw [dif_neg hc]
    simp only [dif_neg hc,Sum.elim_inl]
    rfl

private def originalCCZLevelFaultCount {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (level : ℕ) (h : level ≤ depth) : ℕ :=
  ∑ a : Fin (14^level), if originalCCZLevelFault leaf node level h a then 1 else 0

private theorem originalCCZLevelFaultCount_child {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (level : ℕ) (h : level < depth)
    (rule : ∀ p : CCZTreeNode depth, node p = true →
      2 ≤ (Finset.univ.filter (fun i => originalCCZChildFault leaf node p i = true)).card) :
    2 * originalCCZLevelFaultCount leaf node level (Nat.le_of_lt h) ≤
      originalCCZLevelFaultCount leaf node (level+1) (by omega) := by
  unfold originalCCZLevelFaultCount
  rw [Finset.mul_sum]
  let f (a : Fin (14^(level+1))) := if originalCCZLevelFault leaf node (level+1) (by omega) a then (1 : ℕ) else 0
  change _ ≤ ∑ a, f a
  rw [← (cczTreeChildLevel level).sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro a _
  have ha : originalCCZLevelFault leaf node level (Nat.le_of_lt h) a = node ⟨⟨level,h⟩,a⟩ := dif_pos h
  rw [ha]
  let p : CCZTreeNode depth := ⟨⟨level,h⟩,a⟩
  have hf (i : Fin 14) : f (cczTreeChildLevel level (a,i)) = if originalCCZChildFault leaf node p i then 1 else 0 :=
    congrArg (fun b : Bool => if b then 1 else 0) (originalCCZLevelFault_child leaf node level h a i)
  simp only [hf]
  change 2 * (if node p then 1 else 0) ≤ ∑ i, if originalCCZChildFault leaf node p i then 1 else 0
  by_cases hp : node p = true
  · simp only [hp,if_true,mul_one]
    rw [← Finset.card_filter]
    exact rule p hp
  · have hFalse : node p = false := Bool.eq_false_of_not_eq_true hp
    simp [hFalse]

/-- On the actual original bottom-up node roster, surviving plaintext
faults propagate only when two original child sources are bad. A bad
root therefore requires at least (2^d) bad original leaf copies. -/
theorem originalCCZRoot_badLeafBound {depth : ℕ} (hd : 0 < depth) (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool)
    (rule : ∀ p : CCZTreeNode depth, node p = true →
      2 ≤ (Finset.univ.filter (fun i => originalCCZChildFault leaf node p i = true)).card)
    (bad : node (cczTreeRoot hd) = true) :
    2^depth ≤ (Finset.univ.filter (fun i => leaf i = true)).card := by
  have step (level : ℕ) (h : level ≤ depth) :
      2^level ≤ originalCCZLevelFaultCount leaf node level h := by
    induction level with
    | zero =>
      unfold originalCCZLevelFaultCount originalCCZLevelFault
      simp only [hd,dif_pos]
      change 1 ≤ ∑ a : Fin 1, if node ⟨⟨0,hd⟩,a⟩ then 1 else 0
      rw [Fin.sum_univ_one]
      change 1 ≤ if node (cczTreeRoot hd) = true then 1 else 0
      simp only [bad,if_true,le_refl]
    | succ l ih =>
      have hh : l < depth := by omega
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (ih (Nat.le_of_lt hh))).trans
        (originalCCZLevelFaultCount_child leaf node l hh rule)
  have h := step depth le_rfl
  unfold originalCCZLevelFaultCount originalCCZLevelFault at h
  simp only [Nat.lt_irrefl,Fin.cast_eq_self] at h
  rwa [Finset.card_filter]

/-- The first retained root on an accepting original branch is clean
when fewer than (2^d) original leaves are bad. -/
theorem originalCCZRoot_clean {depth : ℕ} (hd : 0 < depth) (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool)
    (rule : ∀ p : CCZTreeNode depth, node p = true →
      2 ≤ (Finset.univ.filter (fun i => originalCCZChildFault leaf node p i = true)).card)
    (hLeaves : (Finset.univ.filter (fun i => leaf i = true)).card < 2^depth) :
    node (cczTreeRoot hd) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro h
  exact (not_le_of_gt hLeaves) (originalCCZRoot_badLeafBound hd leaf node rule h)

end QSampVerif.TriorthogonalCCZ
