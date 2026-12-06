import Theorems.Lem_QSampVerif_CCZNativeOriginalFaultPropagation
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadBareInput

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8300

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

/-- The single distinguished input of a clean original node is fixed
by the leaf error support. It does not depend on the code permutation
or on the clear dyad refinements of previously processed nodes. -/
noncomputable def originalCCZDistinguishedChild {depth : ℕ} (leaf : Fin (14^depth) → Bool) (node : CCZTreeNode depth) :
    Fin 14 :=
  if h : originalCCZPropagatedFault leaf node = false then
    Classical.choose (originalCCZPropagatedFault_choose leaf node h)
  else 0

theorem originalCCZDistinguishedChild_good {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth) (hClean : originalCCZPropagatedFault leaf node = false)
    (i : Fin 14) (hi : i ≠ originalCCZDistinguishedChild leaf node) :
    originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = false := by
  exact Classical.choose_spec (originalCCZPropagatedFault_choose leaf node hClean) i
    (by simpa only [originalCCZDistinguishedChild,dif_pos hClean] using hi)

/-- Convert the physical frontier's actual fourteen clear origins
into the one-bad input at exactly its distinguished child. -/
theorem originalCCZDistinguishedChild_input {v depth : ℕ} {R : Type*}
    (leaf : Fin (14^depth) → Bool) (node : CCZTreeNode depth)
    (hClean : originalCCZPropagatedFault leaf node = false)
    (clear : MagicSource depth → RegisterBasis v 3 → ℂ)
    (hGood : ∀ i, originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = false →
      clear (node.childSource i) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (η : R → ℂ) (x : Fin 14 → RegisterBasis v 3) (r : R) :
    let b := originalCCZDistinguishedChild leaf node
    (∏ i, clear (node.childSource i) (x i)) * η r =
      originalNodeOneBadChildColumn v b (clear (node.childSource b)) η x r := by
  intro b
  let ψ (i : Fin 14) := clear (node.childSource i) (x i)
  change (∏ i, ψ i) * η r = _
  rw [Fintype.prod_eq_mul_prod_compl b]
  unfold originalNodeOneBadChildColumn
  have hSet : ∀ i : Fin 14, i ∈ ({b}ᶜ : Finset (Fin 14)) ↔ i ≠ b := by simp
  rw [Finset.prod_subtype ({b}ᶜ) hSet ψ]
  apply congrArg (· * η r)
  apply congrArg (ψ b * ·)
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (hGood i.1 (originalCCZDistinguishedChild_good leaf node hClean i.1 i.2)) (x i.1)

end QSampVerif.TriorthogonalCCZ
