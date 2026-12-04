import Theorems.Lem_QSampVerif_CCZNativeOriginalStrictReplay
import Theorems.Lem_QSampVerif_CCZNativeTreeLiveSources

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 10500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

noncomputable section

/-- Every internal child is already present in the literal bottom-up
ledger when its parent first consumes its retained magic state. -/
theorem originalChildOrdinal_lt {depth : ℕ} {n u : CCZTreeNode depth} {i : Fin 14}
    (hChild : n.childSource i = .inr u) : (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal n).val := by
  have hDepth := CCZTreeNode.childInternal_level hChild
  have hn : (cczTreeNodeOrdinal n).val < (cczTreeNodeOrder depth).length :=
    (cczTreeNodeOrdinal n).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
  have hu : (cczTreeNodeOrdinal u).val < (cczTreeNodeOrder depth).length :=
    (cczTreeNodeOrdinal u).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
  by_contra hOrder
  rcases lt_or_eq_of_le (Nat.le_of_not_gt hOrder) with h | h
  · have hLevels := List.pairwise_iff_getElem.mp (cczTreeNodeOrder_bottomUp depth) _ _ hn hu h
    rw [cczTreeNodeOrdinal_at n,cczTreeNodeOrdinal_at u] at hLevels
    change u.1.val ≤ n.1.val at hLevels
    omega
  · have he := cczTreeNodeOrdinal_injective depth (Fin.ext h)
    subst u
    omega

variable {v depth : ℕ}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
variable (K : CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
variable (order : CCZTreeNode depth → Fin 14 → Fin 3 → Bool) (leaf : Fin (14^depth) → RegisterKeys v 3)

abbrev OriginalNodeResult (v : ℕ) := (Fin 14 → Fin 3 → Bool) × RegisterKeys v 42 × ℂ

private def readOriginalChild (n : CCZTreeNode depth)
    (earlier : ∀ q : CCZTreeNode depth, (cczTreeNodeOrdinal q).val < (cczTreeNodeOrdinal n).val → Option (OriginalNodeResult v))
    (i : Fin 14) : RegisterKeys v 3 :=
  match h : n.childSource i with
  | .inl j => leaf j
  | .inr q => (earlier q (originalChildOrdinal_lt h)).elim (leaf ⟨0,by positivity⟩)
      (fun result => result.2.1 ∘ firstCandidateAddress)

/-- Replay the private result at a node from the actual earlier child
records and this node's raw reports. -/
def originalTreeNodeResult (raw : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth) :
    Option (OriginalNodeResult v) :=
  originalNodeStrictResult split tracks π (order n) (K n)
    (readOriginalChild leaf n (fun q _ => originalTreeNodeResult raw q)) n (raw n)
termination_by (cczTreeNodeOrdinal n).val

/-- Extract the exact leaf or retained-child key rows used by the parent. -/
def originalTreeChildKeys (raw : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth) : Fin 14 → RegisterKeys v 3 :=
  readOriginalChild leaf n (fun q _ => originalTreeNodeResult split tracks π K order leaf raw q)

theorem originalTreeNodeResult_eq (raw : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth) :
    originalTreeNodeResult split tracks π K order leaf raw n =
      originalNodeStrictResult split tracks π (order n) (K n) (originalTreeChildKeys split tracks π K order leaf raw n) n (raw n) := by
  conv_lhs => rw [originalTreeNodeResult]
  rfl

theorem originalTreeChildKeys_leaf (raw : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth)
    (i : Fin 14) (l : Fin (14^depth)) (h : n.childSource i = .inl l) :
    originalTreeChildKeys split tracks π K order leaf raw n i = leaf l := by
  unfold originalTreeChildKeys readOriginalChild
  split
  · rename_i j hj
    exact congrArg leaf (Sum.inl.inj (hj.symm.trans h))
  · rename_i q hq
    exact nomatch (h.symm.trans hq)

theorem originalTreeChildKeys_retained (raw : CCZTreeNode depth → OriginalNodeRecords v) (n q : CCZTreeNode depth)
    (i : Fin 14) (h : n.childSource i = .inr q) (answer : OriginalNodeResult v)
    (hAnswer : originalTreeNodeResult split tracks π K order leaf raw q = some answer) :
    originalTreeChildKeys split tracks π K order leaf raw n i = answer.2.1 ∘ firstCandidateAddress := by
  unfold originalTreeChildKeys readOriginalChild
  split
  · rename_i j hj
    exact nomatch (hj.symm.trans h)
  · rename_i q' hq
    have he := Sum.inr.inj (hq.symm.trans h)
    subst q'
    dsimp only
    rw [hAnswer]
    rfl

/-- Future raw reports cannot change the reply checks or keys of an
already completed node. -/
theorem originalTreeNodeResult_congr (left right : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth)
    (hRaw : ∀ q, (cczTreeNodeOrdinal q).val ≤ (cczTreeNodeOrdinal n).val → left q = right q) :
    originalTreeNodeResult split tracks π K order leaf left n = originalTreeNodeResult split tracks π K order leaf right n := by
  induction h : (cczTreeNodeOrdinal n).val using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rw [originalTreeNodeResult_eq,originalTreeNodeResult_eq,hRaw n le_rfl]
    have hChild : originalTreeChildKeys split tracks π K order leaf left n = originalTreeChildKeys split tracks π K order leaf right n := by
      funext i
      unfold originalTreeChildKeys readOriginalChild
      split
      · rfl
      · rename_i q hChild
        have hlt := originalChildOrdinal_lt hChild
        have hEq := ih _ (h ▸ hlt) q (fun u hu => hRaw u (hu.trans hlt.le)) rfl
        dsimp only
        rw [hEq]
    rw [hChild]

theorem originalTreeChildKeys_congr_prefix (left right : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth)
    (hRaw : ∀ q, (cczTreeNodeOrdinal q).val < (cczTreeNodeOrdinal n).val → left q = right q) :
    originalTreeChildKeys split tracks π K order leaf left n = originalTreeChildKeys split tracks π K order leaf right n := by
  funext i
  unfold originalTreeChildKeys readOriginalChild
  split
  · rfl
  · rename_i q hChild
    have hn := originalChildOrdinal_lt hChild
    have he := originalTreeNodeResult_congr split tracks π K order leaf left right q
      (fun u hu => hRaw u (hu.trans_lt hn))
    dsimp only
    rw [he]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
