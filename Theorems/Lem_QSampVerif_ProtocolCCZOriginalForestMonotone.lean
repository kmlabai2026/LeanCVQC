import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPlacement

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 7700

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length

/-- A physical original node cut only consumes packets. The surviving
retained triple already belonged to this node's incoming bank. -/
theorem originalCCZForestSlots_succ_subset
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    R.originalCCZForestSlots lam C (k+1) member ⊆ R.originalCCZForestSlots lam C k member := by
  intro k
  rw [R.originalCCZForestSlots_next lam C member j node]
  refine Set.union_subset ?_ Set.sdiff_subset
  intro a ha
  obtain ⟨r,rfl⟩ := ha
  apply R.originalCCZForestSlots_containsNode lam C member j node
  exact ⟨node.retainedPacket (member j) r,Or.inl ⟨CCZNodeAuxPacket.retained (member j node) r,rfl⟩,rfl⟩

theorem originalCCZForestSlots_antitone (member : R.Roots → CCZPublicMembers depth)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.nodes) :
    R.originalCCZForestSlots lam C j member ⊆ R.originalCCZForestSlots lam C i member := by
  induction j, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j hij ih =>
    have hj' : j < R.nodes := by omega
    let e := R.literalForestNodeEquiv
    obtain ⟨⟨root,node⟩,he⟩ := e.surjective ⟨j,hj'⟩
    have he' : (R.literalForestNodeEquiv (root,node)).val = j := congrArg Fin.val he
    have hStep := R.originalCCZForestSlots_succ_subset (lam := lam) (C := C) member root node
    dsimp only at hStep
    rw [he'] at hStep
    exact hStep.trans (ih (by omega))

theorem originalCCZForestPlaceOn_mono
    (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    {S T : Set (R.OriginalCCZForestSlot lam C)} (h : S ⊆ T) :
    Set.range (R.originalCCZForestPlaceOn geom S) ⊆ Set.range (R.originalCCZForestPlaceOn geom T) := by
  rw [R.originalCCZForestPlaceOn_range,R.originalCCZForestPlaceOn_range]
  rintro _ ⟨a,ha,u,rfl⟩
  exact ⟨a,h ha,u,rfl⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
