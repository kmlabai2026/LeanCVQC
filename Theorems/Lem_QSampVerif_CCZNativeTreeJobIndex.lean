import Theorems.Lem_QSampVerif_CCZNativeRosterLookup

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1250000

namespace QSampVerif.TriorthogonalCCZ

/-- The actual public ordinal of an internal node in the bottom-up
schedule. The same ordinal indexes its consecutive preparation jobs. -/
def cczTreeNodeOrdinal {depth : ℕ} (node : CCZTreeNode depth) : Fin (cczDistillationNodes depth) :=
  ⟨(cczTreeNodeOrder depth).idxOf node,by
    rw [cczDistillationNodes,← cczTreeNodeOrder_length]
    exact List.idxOf_lt_length_of_mem (cczTreeNodeOrder_mem node)⟩

theorem cczTreeNodeOrdinal_at {depth : ℕ} (node : CCZTreeNode depth) :
    (cczTreeNodeOrder depth)[(cczTreeNodeOrdinal node).val]'(by
      rw [cczTreeNodeOrder_length]; exact (cczTreeNodeOrdinal node).isLt) = node :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (cczTreeNodeOrder_mem node))

theorem cczTreeNodeOrdinal_injective (depth : ℕ) : Function.Injective (cczTreeNodeOrdinal (depth := depth)) := by
  intro u v h
  exact (cczTreeNodeOrdinal_at u).symm.trans
    (h ▸ cczTreeNodeOrdinal_at v)

private theorem repeatedJobs_length (n : ℕ) :
    (List.replicate n cczDistillationNodeJobs).flatten.length = n*271 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,
      CCZPreparedAuxPacket.cczDistillationNodeJobs_length,Nat.succ_mul,Nat.add_comm]

private theorem repeatedJobs_at {n : ℕ} (i : Fin n) (j : Fin cczDistillationNodeJobs.length) :
    (List.replicate n cczDistillationNodeJobs).flatten[i.val*271+j.val]'(by
      rw [repeatedJobs_length]
      have hj : j.val < 271 := j.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
      omega) = cczDistillationNodeJobs[j.val] := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hj : j.val < 271 := j.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,zero_mul,zero_add,List.replicate_succ,List.flatten_cons]
      exact List.getElem_append_left j.isLt
    | succ i =>
      simp only [List.replicate_succ,List.flatten_cons,Fin.val_succ]
      rw [List.getElem_append_right (by have := CCZPreparedAuxPacket.cczDistillationNodeJobs_length; omega)]
      apply (List.getElem_eq_iff _).mpr
      rw [show (i.val+1)*271+j.val-cczDistillationNodeJobs.length = i.val*271+j.val by
        have := CCZPreparedAuxPacket.cczDistillationNodeJobs_length; omega]
      exact (List.getElem_eq_iff _).mp (ih i)

/-- The exact position of one node's input job inside the original
CCZ gate's portion of the global accepted roster. -/
def cczTreeAuxGateJob {depth : ℕ} (node : CCZTreeNode depth) (s : CCZPreparedAuxPacket) :
    Fin (gatePreparationJobs (cczDistillationNodes depth) true).length :=
  ⟨cczNodeRosterBase cczEvaluationJobs.length (cczTreeNodeOrdinal node).val+s.job.val,by
    simp only [cczNodeRosterBase,CCZPreparedAuxPacket.cczDistillationNodeJobs_length,gatePreparationJobs,
      List.length_append,repeatedJobs_length]
    have hn := (cczTreeNodeOrdinal node).isLt
    have hs : s.job.val < 271 := s.job.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
    omega⟩

theorem cczTreeAuxGateJob_kind {depth : ℕ} (node : CCZTreeNode depth) (s : CCZPreparedAuxPacket) :
    (gatePreparationJobs (cczDistillationNodes depth) true)[(cczTreeAuxGateJob node s).val] = s.kind := by
  let n := cczDistillationNodes depth
  let i := cczTreeNodeOrdinal node
  let j := s.job
  have hj : j.val < 271 := j.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
  have hIn : i.val*271+j.val < (List.replicate n cczDistillationNodeJobs).flatten.length := by
    rw [repeatedJobs_length]
    have hi := i.isLt
    omega
  have he := List.getElem_append_right' cczEvaluationJobs hIn
  have hb : cczNodeRosterBase cczEvaluationJobs.length i.val+j.val <
      (cczEvaluationJobs ++ (List.replicate n cczDistillationNodeJobs).flatten).length :=
    (cczTreeAuxGateJob node s).isLt
  change (cczEvaluationJobs ++ (List.replicate n cczDistillationNodeJobs).flatten)[cczNodeRosterBase
    cczEvaluationJobs.length i.val+j.val]'hb = _
  apply (List.getElem_eq_iff _).mpr
  rw [show cczNodeRosterBase cczEvaluationJobs.length i.val+j.val = i.val*271+j.val+cczEvaluationJobs.length by
    unfold cczNodeRosterBase
    have hSize := congrArg (fun x : ℕ => x*i.val) CCZPreparedAuxPacket.cczDistillationNodeJobs_length
    omega]
  exact (List.getElem_eq_iff _).mp (he.symm.trans ((repeatedJobs_at i j).trans (s.kind_matches_job)))

end QSampVerif.TriorthogonalCCZ
