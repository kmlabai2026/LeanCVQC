import Theorems.Lem_QSampVerif_CCZNativePreparedAuxRoster
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralReplyTable

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace QSampVerif.TriorthogonalCCZ

open HonestSourceEval

noncomputable section

/-- The original child-first node order identifies each node with its
literal row in the verifier's CCZ ledger. -/
def cczTreeNodeOrdinalEquiv (depth : ℕ) : CCZTreeNode depth ≃ Fin (cczDistillationNodes depth) :=
  Equiv.ofBijective cczTreeNodeOrdinal
    ⟨cczTreeNodeOrdinal_injective depth,cczTreeNodeOrdinal_surjective depth⟩

theorem cczTreeNodeOrder_eq_finRange (depth : ℕ) :
    cczTreeNodeOrder depth = (List.finRange (cczDistillationNodes depth)).map (cczTreeNodeOrdinalEquiv depth).symm := by
  let e := cczTreeNodeOrdinalEquiv depth
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,cczDistillationNodes,cczTreeNodeOrder_length]
  · intro i hLeft hRight
    let j : Fin (cczDistillationNodes depth) := ⟨i,hLeft.trans_eq (cczTreeNodeOrder_length depth)⟩
    have hOrdinal : cczTreeNodeOrdinal (e.symm j) = j := e.apply_symm_apply j
    change (cczTreeNodeOrder depth)[i] = ((List.finRange (cczDistillationNodes depth)).map e.symm)[i]
    rw [List.getElem_map,List.getElem_finRange]
    change (cczTreeNodeOrder depth)[i] = e.symm j
    simpa only [hOrdinal] using cczTreeNodeOrdinal_at (e.symm j)

namespace NativeCCZRun

/-- Reindex the original verifier's CCZ ledger in root-major order. -/
def literalForestNodeEquiv {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) :
    Fin (cczRootJobIndices R.jobs).length × CCZTreeNode depth ≃ Fin R.nodes :=
  (Equiv.prodCongr (Equiv.refl _) (cczTreeNodeOrdinalEquiv depth)).trans finProdFinEquiv

@[simp] theorem literalForestNodeEquiv_apply {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (i : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) :
    R.literalForestNodeEquiv (i,node) = finProdFinEquiv (i,cczTreeNodeOrdinal node) := rfl

/-- The original CCZ node ledger orders roots first and each tree in its
published bottom-up node order. -/
def literalForestReportTable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (A : Type*) :
    (Fin R.nodes → A) ≃ (Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → A) :=
  (Equiv.arrowCongr R.literalForestNodeEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ A)

@[simp] theorem literalForestReportTable_apply {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    {A : Type*} (f : Fin R.nodes → A) (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) :
    R.literalForestReportTable A f j node = f (R.literalForestNodeEquiv (j,node)) := rfl

end NativeCCZRun

end

end QSampVerif.TriorthogonalCCZ
