import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureKet
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartKet

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
attribute [local irreducible] protocolScale protocolPreparationJobs

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun (V lam C) (D lam C) ambient)
variable (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
variable (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaves := R.Roots → Fin (14^D lam C) → RegisterBasis (V lam C) 3 → ℂ

/-- The start image of the actual admitted post-Four density is the
same pure forest state that advances through the original node cuts.
There are no retired reports at this boundary. -/
theorem originalCCZForestStartKet_eq_pure
    (hPerm : B.perm = flatTrapPermutation R.π) (member : R.Roots → CCZPublicMembers (D lam C))
    (leaf : R.Leaves) (idle : R.Roots → CCZTreeNode (D lam C) → RegisterBasis (V lam C) 3 → ℂ) :
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let p := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 member)
    let blank : QState ambient := fun x => if (ambientPacketBasis p x).2 = (fun _ => false) then 1 else 0
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let pad := R.originalCCZForestStartPads B hJobs hSlots
    R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth s leaf =
      R.originalCCZForestPureKet B hJobs 0 member gates reports hSlots (fun j => Sum.elim (leaf j) (idle j))
        pad B.originalTargetCCZOrder fresh (fun _ _ => 1) blank := by
  intro geom p blank fresh pad
  funext x
  let hFresh := targetOriginalFreshPacketPlacement_disjoint B R hJobs hRoster hDepth s
  have hProduct := R.originalCCZForestStartPreparedProduct_cipher B hJobs hRoster hPerm member gates reports hSlots
    leaf B.originalTargetCCZOrder fresh hFresh pad (fun _ _ _ => rfl) x
  let group := R.originalCCZForestStartCipherGroup B hJobs gates reports hSlots leaf B.originalTargetCCZOrder fresh pad x
  let all (j : R.Roots) := (∏ l : Fin (14^D lam C), group (.inl (.inl (j,l)))) *
    (∏ n : CCZTreeNode (D lam C), ∏ u : CCZPreparedAuxJob, group (.inl (.inr (j,n,u))))
  refine (congrArg (fun z : ℂ => z * blank x) hProduct).trans ?_
  have hTree (j : R.Roots) :
      R.originalCCZForestTreeKet B hJobs 0 member gates reports hSlots (fun j => Sum.elim (leaf j) (idle j)) pad j x = all j := by
    have hz : R.originalCCZTreePrefix 0 j = [] := by simp [originalCCZTreePrefix]
    have hr : R.originalCCZTreeRest 0 j = cczTreeNodeOrder (D lam C) := by
      rw [originalCCZTreeRest,hz,List.length_nil,List.drop_zero]
    have hNodes : (cczTreeNodeOrder (D lam C)).toFinset = Finset.univ := by
      ext n
      simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
      exact cczTreeNodeOrder_mem n
    unfold originalCCZForestTreeKet originalArbitraryFrontier
    rw [hz,hr,cczLiveSources_nil,Finset.prod_map,← List.prod_toFinset _ (cczTreeNodeOrder_nodup _),hNodes]
    simp only [Pi.one_apply,mul_one]
    rfl
  unfold originalCCZForestPureKet originalCCZForestFreshKet
  simp only [hTree,mul_one,all,Fintype.prod_sum_type,Fintype.prod_prod_type,Finset.prod_mul_distrib]
  ac_rfl

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
