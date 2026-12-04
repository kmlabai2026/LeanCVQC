import Theorems.Lem_QSampVerif_ProtocolCCZLiteralForestTable
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralRecordFold

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram

/-- Group the literal node ledger by original root, preserving the
child-first order inside every tree. -/
theorem literalForestNodeFold {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    {σ : Type*} (step : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → σ → σ) (seed : σ) :
    (List.finRange R.nodes).foldl (fun s i => let j := R.literalForestNodeEquiv.symm i; step j.1 j.2 s) seed =
      (List.finRange (cczRootJobIndices R.jobs).length).foldl
        (fun s j => (cczTreeNodeOrder depth).foldl (fun t node => step j node t) s) seed := by
  let Roots := Fin (cczRootJobIndices R.jobs).length
  let e := cczTreeNodeOrdinalEquiv depth
  let flat (i : Fin R.nodes) : σ → σ := let j := R.literalForestNodeEquiv.symm i; step j.1 j.2
  let group (j : Roots) := (cczTreeNodeOrder depth).map (step j)
  have hRows : List.ofFn flat = (List.ofFn group).flatten := by
    change List.ofFn (n := (cczRootJobIndices R.jobs).length*cczDistillationNodes depth) flat = _
    rw [List.ofFn_mul flat]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    change List.ofFn _ = (cczTreeNodeOrder depth).map (step j)
    rw [cczTreeNodeOrder_eq_finRange,List.map_map,← List.ofFn_eq_map]
    apply congrArg List.ofFn
    funext k
    let idx : Fin R.nodes := finProdFinEquiv (j,k)
    have hAt : (⟨j.val*cczDistillationNodes depth+k.val,by
      have h := idx.isLt
      change k.val+cczDistillationNodes depth*j.val < R.nodes at h
      rwa [Nat.mul_comm,Nat.add_comm]⟩ : Fin R.nodes) = idx := Fin.ext (by
        change j.val*cczDistillationNodes depth+k.val = k.val+cczDistillationNodes depth*j.val
        ac_rfl)
    change flat ⟨j.val*cczDistillationNodes depth+k.val,_⟩ = step j (e.symm k)
    have hIndex : R.literalForestNodeEquiv (j,e.symm k) = idx := by
      rw [literalForestNodeEquiv_apply]
      exact congrArg (fun q => finProdFinEquiv (j,q)) (e.apply_symm_apply k)
    exact (congrArg flat hAt).trans (congrArg (fun q : Roots × CCZTreeNode depth => step q.1 q.2)
      ((congrArg R.literalForestNodeEquiv.symm hIndex).symm.trans (R.literalForestNodeEquiv.symm_apply_apply _)))
  have hFold := congrArg (fun rows : List (σ → σ) => rows.foldl (fun s f => f s) seed) hRows
  rw [List.ofFn_eq_map,List.foldl_map,List.ofFn_eq_map,← List.flatMap_def,List.foldl_flatMap] at hFold
  simpa only [flat,group,List.foldl_map] using hFold

/-- Applying the original flat quantum record ledger agrees with
replaying each complete physical tree in the active root order. -/
theorem literalForestRecordFold {v depth ambient gates reports : ℕ} (R : NativeCCZRun v depth ambient)
    (record : Fin R.nodes → Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports)
    (step : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → QState ambient → QState ambient)
    (hNode : ∀ j node ψ, (List.ofFn (record (R.literalForestNodeEquiv (j,node)))).foldl sharedEvalCoreStep ψ = step j node ψ)
    (ψ : QState ambient) :
    (List.ofFn ((R.literalNodeReplyTable (SharedEvalRecord ambient gates reports)).symm record)).foldl sharedEvalCoreStep ψ =
      (List.finRange (cczRootJobIndices R.jobs).length).foldl
        (fun φ j => (cczTreeNodeOrder depth).foldl (fun q n => step j n q) φ) ψ := by
  rw [R.literalNodeRecordFold]
  refine Eq.trans ?_ (R.literalForestNodeFold step ψ)
  have h (a : QState ambient) (i : Fin R.nodes) :
      (List.ofFn (record i)).foldl sharedEvalCoreStep a =
        let j := R.literalForestNodeEquiv.symm i; step j.1 j.2 a := by
    obtain ⟨⟨j,n⟩,rfl⟩ := R.literalForestNodeEquiv.surjective i
    simpa only [Equiv.symm_apply_apply] using hNode j n a
  exact congrArg (fun f => (List.finRange R.nodes).foldl f ψ) (funext fun a => funext fun i => h a i)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
