import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace QSampVerif

/-- A complete distillation tree with a plaintext-fault label at each node. The node label
records the fault status after its block has been processed on an accepting branch. -/
inductive DistillationTree (arity : ℕ) : ℕ → Type
  | leaf (bad : Bool) : DistillationTree arity 0
  | node {height : ℕ} (bad : Bool) (children : Fin arity → DistillationTree arity height) :
      DistillationTree arity (height + 1)

namespace DistillationTree

variable {arity height : ℕ}

/-- Fault status of the root. -/
def rootBad : DistillationTree arity height → Bool
  | .leaf bad => bad
  | .node bad _ => bad

/-- The original number of bad leaf copies. -/
def badLeafCount : {h : ℕ} → DistillationTree arity h → ℕ
  | _, .leaf bad => if bad then 1 else 0
  | _, .node _ children => ∑ i, (children i).badLeafCount

/-- The local accepted-block rule. A surviving bad parent requires at least two bad children. -/
def obeysFaultRule : {h : ℕ} → DistillationTree arity h → Prop
  | _, .leaf _ => True
  | _, .node bad children =>
      (bad = true → 2 ≤ (Finset.univ.filter fun i => (children i).rootBad).card) ∧
        ∀ i, (children i).obeysFaultRule

/-- The counting lemmas of Sections 7 and 10 apply to both the four-input and fourteen-input
trees. From the local fault rule, a bad root at depth `height` requires `2^height` bad leaves. -/
theorem pow_le_badLeafCount (T : DistillationTree arity height) (hRule : T.obeysFaultRule)
    (hRoot : T.rootBad = true) : 2 ^ height ≤ T.badLeafCount := by
  induction T with
  | leaf bad =>
    have hBad : bad = true := hRoot
    simp [badLeafCount, hBad]
  | @node h bad children ih =>
    obtain ⟨hNode, hChildren⟩ := hRule
    let badChildren := (Finset.univ : Finset (Fin arity)).filter (fun i => (children i).rootBad)
    have hCard : 2 ≤ badChildren.card := hNode hRoot
    calc
      _ ≤ badChildren.card * 2 ^ h := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hCard
      _ = ∑ _i ∈ badChildren, 2 ^ h := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ badChildren, (children i).badLeafCount := by
        apply Finset.sum_le_sum
        intro i hi
        exact ih i (hChildren i) (Finset.mem_filter.mp hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- In the four-input case the same bound is the square root of the number of leaves. -/
theorem sqrt_le_badLeafCount (T : DistillationTree 4 height) (hRule : T.obeysFaultRule)
    (hRoot : T.rootBad = true) : (4 ^ height).sqrt ≤ T.badLeafCount := by
  rw [show (4 : ℕ) ^ height = (2 ^ height) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; rfl,
    Nat.sqrt_eq']
  exact pow_le_badLeafCount T hRule hRoot

end DistillationTree

end QSampVerif
