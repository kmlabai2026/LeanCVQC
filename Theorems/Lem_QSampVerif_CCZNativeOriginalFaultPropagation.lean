import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeSupport
import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeReports

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

/-- The original chronological tree flags a retained parent exactly
when at least two of the fourteen physical inputs are flagged. -/
noncomputable def originalCCZPropagatedFault {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth) : Bool :=
  decide (2 ≤ (Finset.univ.filter (fun i : Fin 14 =>
    (match _h : node.childSource i with
     | .inl j => leaf j
     | .inr child => originalCCZPropagatedFault leaf child) = true)).card)
termination_by (cczTreeNodeOrdinal node).val
decreasing_by all_goals exact CCZGlobalPreparationLayout.originalChildOrdinal_lt _h

/-- The actual propagated flag reads the same original live child
addresses as the physical frontier. -/
theorem originalCCZPropagatedFault_eq {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth) :
    originalCCZPropagatedFault leaf node =
      decide (2 ≤ (Finset.univ.filter (fun i =>
        originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = true)).card) := by
  have hChild : (fun i : Fin 14 =>
      (match h : node.childSource i with
       | .inl j => leaf j
       | .inr child => originalCCZPropagatedFault leaf child)) =
      originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node := by
    funext i
    unfold originalCCZChildFault
    cases node.childSource i <;> rfl
  rw [originalCCZPropagatedFault]
  exact congrArg (fun f : Fin 14 → Bool => decide (2 ≤ (Finset.univ.filter (fun i => f i = true)).card)) hChild

/-- A below-threshold original node has a deterministic one-bad
description even when all its children are authenticated. -/
theorem originalCCZPropagatedFault_choose {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth) (h : originalCCZPropagatedFault leaf node = false) :
    ∃ bad : Fin 14, ∀ i : Fin 14, i ≠ bad →
      originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = false := by
  let children := Finset.univ.filter (fun i =>
    originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = true)
  have hc : children.card ≤ 1 := by
    rw [originalCCZPropagatedFault_eq] at h
    have h' : ¬ 2 ≤ children.card := of_decide_eq_false h
    omega
  by_cases hEmpty : children.Nonempty
  · obtain ⟨bad,hbad⟩ := hEmpty
    refine ⟨bad,fun i hi => ?_⟩
    by_contra! hTrue
    have hMem : i ∈ children := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.eq_true_of_not_eq_false hTrue⟩
    exact hi ((Finset.card_le_one.mp hc) i hMem bad hbad)
  · refine ⟨0,fun i _ => ?_⟩
    by_contra! hTrue
    exact hEmpty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.eq_true_of_not_eq_false hTrue⟩⟩

/-- With fewer than the original (2^{depth}) marked leaves, the
completed original physical frontier contains only the clean root. -/
theorem originalCCZPropagatedFault_terminal {depth : ℕ} (hDepth : 0 < depth)
    (leaf : Fin (14^depth) → Bool) (hLeaves : (Finset.univ.filter (fun i => leaf i = true)).card < 2^depth) :
    originalCCZBadSources leaf (originalCCZPropagatedFault leaf) (cczTreeNodeOrder depth) = ∅ := by
  apply originalCCZBadSources_terminal hDepth leaf (originalCCZPropagatedFault leaf) _ hLeaves
  intro node h
  rw [originalCCZPropagatedFault_eq] at h
  exact of_decide_eq_true h

end QSampVerif.TriorthogonalCCZ
