import Theorems.Lem_QSampVerif_NativeDistillationTreeOrder
import Theorems.Lem_QSampVerif_NativeDistillationRound

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms.Complexity

/-- The authenticated leaf addressing plan places all live and consumed
registers directly on their original selected physical wires. -/
def FourTreeNode.placement {depth width ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin width ↪ Fin ambient) : Fin 4 × Fin width ↪ Fin ambient where
  toFun q := leaves (node.childLeaf q.1,q.2)
  inj' := by
    intro a b he
    have h := leaves.injective he
    exact Prod.ext (node.childLeaf.injective (congrArg Prod.fst h))
      (congrArg (fun q : Fin (4^depth) × Fin width => q.2) h)

/-- The physical base round for one node takes its four children from the
correct active subtrees, without allocating new quantum registers. -/
def FourTreeNode.roundStep {depth width ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin width → Bool) (leaves : Fin (4^depth) × Fin width ↪ Fin ambient) : RoundStep ambient :=
  nativeDistillationRound pattern (node.placement leaves)

theorem FourTreeNode.roundStep_valid {depth width ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin width → Bool) (leaves : Fin (4^depth) × Fin width ↪ Fin ambient) :
    let s := node.roundStep pattern leaves
    s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ,LayerOk l :=
  nativeDistillationRound_valid pattern (node.placement leaves)

/-- Every physical word consumed at a higher node is exactly a surviving
word of an earlier node at the immediately preceding height. -/
theorem FourTreeNode.childPlacement_root {depth width ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin width ↪ Fin ambient) (child : Fin 4) (hLevel : 0 < node.1.val) :
    ∃ prior : FourTreeNode depth, prior.1.val+1 = node.1.val ∧
      ∀ i : Fin width, prior.placement leaves (0,i) = node.placement leaves (child,i) := by
  obtain ⟨prior,hh,he⟩ := fourTreeChild_root node child hLevel
  refine ⟨prior,hh,fun i => ?_⟩
  exact congrArg (fun leaf => leaves (leaf,i)) he

/-- The root, when it exists, keeps the very first selected leaf. -/
theorem FourTreeNode.root_leaf_zero {depth : ℕ} (node : FourTreeNode depth) (hRoot : node.1.val+1 = depth) :
    (node.childLeaf 0).val = 0 := by
  have hCount : 4^(depth-(node.1.val+1)) = 1 := by rw [hRoot,Nat.sub_self,pow_zero]
  have hBound : node.2.val < 1 := node.2.isLt.trans_le hCount.le
  have hNode : node.2.val = 0 := by omega
  change node.2.val*4^(node.1.val+1)+0*4^node.1.val = _
  simp [hNode]

end QSampVerif.Distillation
