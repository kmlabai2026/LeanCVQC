import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestCutPads
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadSlots

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open TrapCode CCZInjection Distillation

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (R T : NativeCCZRun v depth ambient)

private abbrev Roots (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev M (R : NativeCCZRun v depth ambient) := R.Roots → CCZPublicMembers depth

/-- Changing original private tape records preserves the root index and
its physical packet name when the public preparation job list is fixed. -/
def originalCCZRootIndexEquiv (h : R.jobs = T.jobs) : R.Roots ≃ T.Roots :=
  finCongr (congrArg (List.length ∘ cczRootJobIndices) h)

def originalCCZForestSlotTransport (h : R.jobs = T.jobs) :
    R.OriginalCCZForestSlot lam C ≃ T.OriginalCCZForestSlot lam C :=
  ((R.originalCCZRootIndexEquiv T h).prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _)

theorem literalForestNodeEquiv_of_jobs (h : R.jobs = T.jobs)
    (j : R.Roots) (n : CCZTreeNode depth) :
    (T.literalForestNodeEquiv (R.originalCCZRootIndexEquiv T h j,n)).val = (R.literalForestNodeEquiv (j,n)).val := by
  rw [T.literalForestNodeEquiv_val,R.literalForestNodeEquiv_val]
  rfl

theorem originalCCZForestSlotTransport_mem (h : R.jobs = T.jobs) (k : ℕ) (member : R.M)
    (p : R.OriginalCCZForestSlot lam C) :
    R.originalCCZForestSlotTransport T h p ∈ T.originalCCZForestSlots lam C k
      (member ∘ (R.originalCCZRootIndexEquiv T h).symm) ↔
    p ∈ R.originalCCZForestSlots lam C k member := by
  cases R
  cases T
  cases h
  rcases p with ⟨j,a⟩|p
  · simp only [originalCCZForestSlotTransport,originalCCZRootIndexEquiv,finCongr_refl,Equiv.refl_symm]
    rfl
  · rfl

/-- The canonical occupied-slot chart is independent of the original
private keys, order coins, and verifier record. -/
noncomputable def originalCCZForestOccupiedTransport (h : R.jobs = T.jobs) (k : ℕ) (member : R.M) :
    R.originalCCZForestSlots lam C k member ≃
      T.originalCCZForestSlots lam C k (member ∘ (R.originalCCZRootIndexEquiv T h).symm) :=
  (R.originalCCZForestSlotTransport T h).subtypeEquiv (fun p => (R.originalCCZForestSlotTransport_mem T h k member p).symm)

theorem originalCCZForestSlotTransport_nodeMem (h : R.jobs = T.jobs) (member : R.M)
    (j : R.Roots) (n : CCZTreeNode depth) (p : R.OriginalCCZForestSlot lam C) :
    R.originalCCZForestSlotTransport T h p ∈ T.originalCCZForestNodeSlots lam C
      (R.originalCCZRootIndexEquiv T h j) n (member j) ↔
    p ∈ R.originalCCZForestNodeSlots lam C j n (member j) := by
  cases R
  cases T
  cases h
  rcases p with ⟨i,a⟩|p
  · simp only [originalCCZForestSlotTransport,originalCCZRootIndexEquiv,finCongr_refl]
    rfl
  · simp only [originalCCZForestSlotTransport,originalCCZRootIndexEquiv,finCongr_refl]
    rfl

theorem originalCCZForestSlotTransport_outsideMem (h : R.jobs = T.jobs) (member : R.M)
    (j : R.Roots) (n : CCZTreeNode depth) (p : R.OriginalCCZForestSlot lam C) :
    R.originalCCZForestSlotTransport T h p ∈
      T.originalCCZForestSlots lam C (T.literalForestNodeEquiv (R.originalCCZRootIndexEquiv T h j,n)).val
        (member ∘ (R.originalCCZRootIndexEquiv T h).symm) \
      T.originalCCZForestNodeSlots lam C (R.originalCCZRootIndexEquiv T h j) n (member j) ↔
    p ∈ R.originalCCZForestSlots lam C (R.literalForestNodeEquiv (j,n)).val member \
      R.originalCCZForestNodeSlots lam C j n (member j) := by
  rw [R.literalForestNodeEquiv_of_jobs T h]
  exact and_congr (R.originalCCZForestSlotTransport_mem T h _ member p)
    ((R.originalCCZForestSlotTransport_nodeMem T h member j n p).not)

theorem mem_originalCCZTreeRest_iff (past : ℕ) (j : R.Roots) (n : CCZTreeNode depth) :
    n ∈ R.originalCCZTreeRest past j ↔ past ≤ (R.literalForestNodeEquiv (j,n)).val := by
  refine ⟨fun h => Nat.le_of_not_gt (fun hlt => R.originalCCZTreeRest_disjointPrefix past j
    ((R.mem_originalCCZTreePrefix past j n).2 hlt) h),?_⟩
  intro h
  have hFull : n ∈ cczTreeNodeOrder depth := List.mem_iff_getElem.mpr
    ⟨(cczTreeNodeOrdinal n).val,by rw [cczTreeNodeOrder_length]; exact (cczTreeNodeOrdinal n).isLt,cczTreeNodeOrdinal_at n⟩
  have hCut : R.originalCCZTreePrefix past j ++ R.originalCCZTreeRest past j = cczTreeNodeOrder depth := by
    unfold originalCCZTreeRest originalCCZTreePrefix
    rw [List.length_take]
    by_cases h : past-j.val*cczDistillationNodes depth ≤ (cczTreeNodeOrder depth).length
    · rw [min_eq_left h,List.take_append_drop]
    · have h' := Nat.le_of_not_ge h
      rw [min_eq_right h',List.take_of_length_le h',List.drop_length,List.append_nil]
  rw [← hCut,List.mem_append] at hFull
  exact hFull.resolve_left (fun hm => Nat.not_lt_of_ge h ((R.mem_originalCCZTreePrefix past j n).1 hm))

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
