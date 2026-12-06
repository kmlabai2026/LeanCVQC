import Theorems.Lem_QSampVerif_CCZNativeTreeRosterDisjoint
import Theorems.Lem_QSampVerif_ProtocolCCZRun

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval Distillation
open scoped Classical

private theorem ccz_block_rest_excludes_ccz (nodes : ℕ) :
    ∃ rest, gatePreparationJobs nodes true = .ccz :: rest ∧ PreparationTreeKind.ccz ∉ rest := by
  let rest := cczEvaluationJobs.tail ++ (List.replicate nodes cczDistillationNodeJobs).flatten
  have hAux : PreparationTreeKind.ccz ∉ (List.replicate nodes cczDistillationNodeJobs).flatten := by
    intro h
    obtain ⟨block,hBlock,hMember⟩ := List.mem_flatten.mp h
    exact (by decide : PreparationTreeKind.ccz ∉ cczDistillationNodeJobs)
      ((List.mem_replicate.mp hBlock).2 ▸ hMember)
  exact ⟨rest,rfl,by simpa only [rest,List.mem_append,not_or] using And.intro (by decide : PreparationTreeKind.ccz ∉ cczEvaluationJobs.tail) hAux⟩

private theorem ccz_is_first_inside (depth : ℕ) (before after : List PreparationTreeKind) (j : ℕ)
    (hStart : before.length ≤ j) (hEnd : j < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length)
    (hKind : (cczGlobalJobs depth before after)[j]? = some .ccz) : j = before.length := by
  let block := gatePreparationJobs (cczDistillationNodes depth) true
  change j < before.length+block.length at hEnd
  have hIndex : j-before.length < block.length := by omega
  have hLocal : block[j-before.length]? = some .ccz := by
    unfold cczGlobalJobs at hKind
    rw [List.append_assoc,List.getElem?_append_right hStart,List.getElem?_append_left hIndex] at hKind
    exact hKind
  obtain ⟨rest,hr,hNot⟩ := ccz_block_rest_excludes_ccz (cczDistillationNodes depth)
  change block = .ccz :: rest at hr
  rw [hr] at hLocal
  cases he : j-before.length with
  | zero => omega
  | succ i =>
    rw [he,List.getElem?_cons_succ] at hLocal
    exact (hNot (List.mem_of_getElem? hLocal)).elim

/-- After a root's leaf job, every later preparation in its original
block is a Four auxiliary. -/
theorem cczGlobalJob_nonCCZ_of_inside (depth : ℕ) (before after : List PreparationTreeKind)
    (j : Fin (cczGlobalJobs depth before after).length)
    (hStart : before.length < j.val)
    (hEnd : j.val < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length) :
    (cczGlobalJobs depth before after)[j] ≠ .ccz := by
  intro hKind
  have h : (cczGlobalJobs depth before after)[j.val]? = some .ccz :=
    (List.getElem?_eq_getElem j.isLt).trans (congrArg some hKind)
  exact (Nat.ne_of_gt hStart) (ccz_is_first_inside depth before after j.val hStart.le hEnd h)

private theorem ccz_position (jobs : List PreparationTreeKind) (j : Fin (cczRootJobIndices jobs).length) :
    jobs[(cczRootJobIndices jobs)[j]]? = some .ccz := by
  have hMem := List.getElem_mem (h := j.isLt)
  rcases List.mem_filter.mp hMem with ⟨hRange,hKind⟩
  have hc := List.mem_range.mp hRange
  rw [List.getD_eq_getElem _ _ hc,decide_eq_true_eq] at hKind
  change jobs[(cczRootJobIndices jobs)[j.val]]? = _
  rw [List.getElem?_eq_getElem hc,hKind]

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

/-- Distinct root positions occupy separate gate intervals in the
original shared roster. -/
theorem NativeCCZRun.rootAt_intervals (j k : Fin (cczRootJobIndices R.jobs).length) (hNe : j ≠ k) :
    let left := (R.rootAt j).before.length
    let right := (R.rootAt k).before.length
    let block := (gatePreparationJobs (cczDistillationNodes depth) true).length
    left+block ≤ right ∨ right+block ≤ left := by
  let J := R.rootAt j
  let K := R.rootAt k
  have hKindJ : (cczGlobalJobs depth K.before K.after)[J.before.length]? = some .ccz := by
    rw [← K.jobsEq,J.prefixLength]
    exact ccz_position R.jobs j
  have hKindK : (cczGlobalJobs depth J.before J.after)[K.before.length]? = some .ccz := by
    rw [← J.jobsEq,K.prefixLength]
    exact ccz_position R.jobs k
  have hNodup : (cczRootJobIndices R.jobs).Nodup := List.nodup_range.filter _
  have hStarts : J.before.length ≠ K.before.length := by
    intro h
    exact hNe (hNodup.injective_get ((J.prefixLength.symm.trans h).trans K.prefixLength))
  change J.before.length+_ ≤ K.before.length ∨ K.before.length+_ ≤ J.before.length
  rcases lt_or_gt_of_ne hStarts with hLt | hLt
  · left
    by_contra h
    exact hStarts (ccz_is_first_inside depth J.before J.after K.before.length hLt.le (Nat.lt_of_not_ge h) hKindK).symm
  · right
    by_contra h
    exact hStarts (ccz_is_first_inside depth K.before K.after J.before.length hLt.le (Nat.lt_of_not_ge h) hKindJ)

/-- The literal CCZ controller assigns each root a disjoint original
physical block, independently of the private selected members. -/
theorem NativeCCZRun.rootAt_disjoint (j k : Fin (cczRootJobIndices R.jobs).length) (hNe : j ≠ k) :
    Disjoint (Set.range (R.rootAt j).layout.place) (Set.range (R.rootAt k).layout.place) := by
  let J := R.rootAt j
  let K := R.rootAt k
  exact J.layout.trees_disjoint_of_roster K.layout (K.jobsEq.symm.trans J.jobsEq)
    (K.rosterEq.trans J.rosterEq.symm) (R.rootAt_intervals j k hNe)

/-- The resource chart of a target CCZ ignores every different
completed Section 10 tree's physical packets. -/
theorem NativeCCZRun.rootAt_disjoint_frozen (j k : Fin (cczRootJobIndices R.jobs).length) (hNe : j ≠ k)
    (hDepth : 0 < depth) (state : NativeCCZKeyState v) :
    Disjoint (Set.range (R.rootAt j).layout.place)
      (targetFrozenCCZWires (R.rootAt k).layout hDepth (k.val*cczDistillationNodes depth) state) := by
  let J := R.rootAt j
  let K := R.rootAt k
  exact J.layout.tree_disjoint_frozen_of_roster K.layout (K.jobsEq.symm.trans J.jobsEq)
    (K.rosterEq.trans J.rosterEq.symm) (R.rootAt_intervals j k hNe) hDepth _ state

end QSampVerif.TriorthogonalCCZ
