import Theorems.Lem_QSampVerif_ProtocolCCZLiteralReplyTable
import Theorems.Lem_QSampVerif_NativeSharedCoreTrajectory

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram

/-- The original flat physical records enumerate exactly the node
blocks in verifier order and the literal operation order within each. -/
theorem literalNodeRecordList {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (record : Fin R.nodes → Fin cczDistillationNodeRounds → Word) :
    List.ofFn ((R.literalNodeReplyTable Word).symm record) =
      (List.ofFn fun i => List.ofFn (record i)).flatten := by
  let row : Fin (R.nodes*cczDistillationNodeRounds) → Word := (R.literalNodeReplyTable Word).symm record
  change List.ofFn row = _
  rw [List.ofFn_mul row]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext k
  let j : Fin R.horizon := finProdFinEquiv (i,k)
  have hAt : j.val = i.val*cczDistillationNodeRounds+k.val := by
    change k.val+cczDistillationNodeRounds*i.val = _
    ac_rfl
  have hLt : i.val*cczDistillationNodeRounds+k.val < R.horizon := hAt ▸ j.isLt
  change row (⟨i.val*cczDistillationNodeRounds+k.val,hLt⟩ : Fin R.horizon) = record i k
  have h := congrFun (congrFun ((R.literalNodeReplyTable Word).apply_symm_apply record) i) k
  have hRow : row j = record i k := by simpa only [literalNodeReplyTable_apply] using h
  exact (congrArg row (Fin.ext hAt.symm)).trans hRow

/-- Complete original CCZ report paths apply the physical node projectors
in chronological order at the original ambient width. -/
theorem literalNodeRecordFold {v depth ambient gates reports : ℕ} (R : NativeCCZRun v depth ambient)
    (record : Fin R.nodes → Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports)
    (ψ : QState ambient) :
    (List.ofFn ((R.literalNodeReplyTable (SharedEvalRecord ambient gates reports)).symm record)).foldl sharedEvalCoreStep ψ =
      (List.finRange R.nodes).foldl (fun φ i => (List.ofFn (record i)).foldl sharedEvalCoreStep φ) ψ := by
  rw [R.literalNodeRecordList,List.ofFn_eq_map,← List.flatMap_def,List.foldl_flatMap]

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
