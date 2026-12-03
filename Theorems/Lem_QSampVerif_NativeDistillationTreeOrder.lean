import Theorems.Lem_QSampVerif_DistillationAdaptiveTree

set_option autoImplicit false

namespace QSampVerif.Distillation

/-- Internal nodes indexed by height above the already prepared leaf
bank. Height zero represents the first four-to-one layer. -/
abbrev FourTreeNode (depth : ℕ) := Σ h : Fin depth, Fin (4^(depth-(h.val+1)))

/-- The original address of the active ciphertext of a child is the
first leaf of that child's subtree. -/
def FourTreeNode.childLeaf {depth : ℕ} (node : FourTreeNode depth) : Fin 4 ↪ Fin (4^depth) where
  toFun i := ⟨node.2.val*4^(node.1.val+1)+i.val*4^node.1.val,by
    let a := 4^node.1.val
    let b := 4^(node.1.val+1)
    have hb : b = 4*a := by simp only [a,b,pow_succ']
    have hTerm : i.val*a < b := by rw [hb]; exact Nat.mul_lt_mul_of_pos_right i.isLt (Nat.pow_pos (by decide))
    have hPow : 4^(depth-(node.1.val+1))*b = 4^depth := by
      dsimp only [b]
      rw [← pow_add, Nat.sub_add_cancel node.1.isLt]
    calc
      _ < node.2.val*b + b := Nat.add_lt_add_left hTerm _
      _ = (node.2.val+1)*b := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ 4^(depth-(node.1.val+1))*b := Nat.mul_le_mul_right b node.2.isLt
      _ = 4^depth := hPow⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change node.2.val*4^(node.1.val+1)+i.val*4^node.1.val =
      node.2.val*4^(node.1.val+1)+j.val*4^node.1.val at he
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) (Nat.add_left_cancel he)

/-- Visit every level from leaves to root, with left-to-right node
positions within a level. -/
def fourTreeNodeOrder (depth : ℕ) : List (FourTreeNode depth) :=
  (List.finRange depth).flatMap fun h => (List.finRange (4^(depth-(h.val+1)))).map (fun i => ⟨h,i⟩)

theorem fourTreeNodeOrder_mem {depth : ℕ} (node : FourTreeNode depth) : node ∈ fourTreeNodeOrder depth := by
  obtain ⟨h,i⟩ := node
  exact List.mem_flatMap.mpr ⟨h,List.mem_finRange h,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

/-- Moving up a level keeps exactly the previous first-child register
from each of the four subtrees. No output copy is moved or prepared again. -/
theorem fourTreeChild_root {depth : ℕ} (node : FourTreeNode depth) (child : Fin 4)
    (hLevel : 0 < node.1.val) :
    ∃ childNode : FourTreeNode depth, childNode.1.val+1 = node.1.val ∧
      childNode.childLeaf 0 = node.childLeaf child := by
  let h : Fin depth := ⟨node.1.val-1,lt_of_le_of_lt (Nat.sub_le ..) node.1.isLt⟩
  have hh : h.val+1 = node.1.val := Nat.sub_add_cancel hLevel
  have hCount : 4^(depth-(h.val+1)) = 4*4^(depth-(node.1.val+1)) := by
    rw [hh,show depth-node.1.val = depth-(node.1.val+1)+1 by have := node.1.isLt; omega,pow_succ']
  let c : Fin (4^(depth-(h.val+1))) := ⟨4*node.2.val+child.val,by
    rw [hCount]
    calc
      _ < 4*node.2.val+4 := Nat.add_lt_add_left child.isLt _
      _ = 4*(node.2.val+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ ≤ 4*4^(depth-(node.1.val+1)) := Nat.mul_le_mul_left _ node.2.isLt⟩
  refine ⟨⟨h,c⟩,hh,?_⟩
  apply Fin.ext
  change (4*node.2.val+child.val)*4^(h.val+1)+0*4^h.val =
    node.2.val*4^(node.1.val+1)+child.val*4^node.1.val
  rw [hh,pow_succ']
  ring

end QSampVerif.Distillation
