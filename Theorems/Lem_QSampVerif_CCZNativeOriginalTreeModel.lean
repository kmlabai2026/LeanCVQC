import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeReports
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeModel
import Theorems.Lem_QSampVerif_CCZNativeTreeReplay

set_option autoImplicit false
set_option maxHeartbeats 170000

set_option maxRecDepth 10000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

attribute [local irreducible] originalNodeStrictResult originalNodeDecodedCandidates originalUseDecodedCandidate

noncomputable section

variable {v depth : ℕ}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
variable (K : CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
variable (order : CCZTreeNode depth → Fin 14 → Fin 3 → Bool) (leaf : Fin (14^depth) → RegisterKeys v 3)

/-- A strict report family has one accepted original private record at
each node, with the earlier retained keys used exactly once as inputs. -/
def OriginalTreeStrict (raw : CCZTreeNode depth → OriginalNodeRecords v) : Prop :=
  ∀ n, (originalTreeNodeResult split tracks π K order leaf raw n).isSome = true

/-- Build the analytic tree model directly from the strict original
records. Each parent uses the keys that its children actually retained. -/
theorem originalTreeModel_fromStrict (raw : CCZTreeNode depth → OriginalNodeRecords v)
    (hValid : OriginalTreeStrict split tracks π K order leaf raw) :
    ∃ (member : CCZPublicMembers depth) (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
      (∀ n, originalTreeNodeResult split tracks π K order leaf raw n = some (member n,(model n).final,(model n).decoderScalar)) ∧
      (∀ n, (model n).useRaw = (raw n).1 ∧ (model n).syndromeRaw = (raw n).2.1 ∧ (model n).decoderRaw = (raw n).2.2 ∧
        (model n).order = order n) ∧
      (∀ n i, childInitialKeys n member split tracks π (model n) i = treeSourceKeys member split tracks π model leaf (n.childSource i)) ∧
      ∀ n, OriginalNodeReplayMatches split tracks π n member (K n) (originalTreeChildKeys split tracks π K order leaf raw n) (order n) (raw n) (model n) := by
  let answer (n : CCZTreeNode depth) : OriginalNodeResult v :=
    (originalTreeNodeResult split tracks π K order leaf raw n).get (hValid n)
  have hAnswer (n : CCZTreeNode depth) : originalTreeNodeResult split tracks π K order leaf raw n = some (answer n) :=
    (Option.some_get (hValid n)).symm
  let member : CCZPublicMembers depth := fun n => (answer n).1
  let child := originalTreeChildKeys split tracks π K order leaf raw
  have hStrict (n : CCZTreeNode depth) : OriginalNodeStrictReplayAt split tracks π (order n) (K n) (child n) n (raw n) := by
    apply (originalNodeStrictResult_isSome split tracks π (order n) (K n) (child n) n (raw n)).mp
    rw [← originalTreeNodeResult_eq split tracks π K order leaf raw n]
    exact hValid n
  have hMember (n : CCZTreeNode depth) : member n = originalNodeDerivedMembers split tracks π (order n) (K n) (child n) (raw n).1 := by
    have h := (originalTreeNodeResult_eq split tracks π K order leaf raw n).symm.trans (hAnswer n)
    exact originalNodeStrictResult_member split tracks π (order n) (K n) (child n) n (raw n) (answer n) h
  have hAt (n : CCZTreeNode depth) :
      ∃ model : HonestPlacedNodeReplay (v := v) n member split tracks π,
        originalTreeNodeResult split tracks π K order leaf raw n = some (member n,model.final,model.decoderScalar) ∧
        model.useRaw = (raw n).1 ∧ model.syndromeRaw = (raw n).2.1 ∧ model.decoderRaw = (raw n).2.2 ∧ model.order = order n ∧
        (∀ i, childInitialKeys n member split tracks π model i = child n i) ∧
        OriginalNodeReplayMatches split tracks π n member (K n) (child n) (order n) (raw n) model := by
    rw [originalTreeNodeResult_eq]
    exact originalNodeModel_fromStrict split tracks π n member (K n) (child n) (order n) (raw n) (hStrict n) (hMember n)
  choose model hModel using hAt
  refine ⟨member,model,fun n => (hModel n).1,fun n => ⟨(hModel n).2.1,(hModel n).2.2.1,(hModel n).2.2.2.1,(hModel n).2.2.2.2.1⟩,?_,
    fun n => (hModel n).2.2.2.2.2.2⟩
  intro n i
  rw [(hModel n).2.2.2.2.2.1 i]
  cases h : n.childSource i with
  | inl l => exact originalTreeChildKeys_leaf split tracks π K order leaf raw n i l h
  | inr q => exact originalTreeChildKeys_retained split tracks π K order leaf raw n q i h _ (hModel q).1

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
