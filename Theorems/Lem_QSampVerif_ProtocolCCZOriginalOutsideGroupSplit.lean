import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOutsideGroups

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9400

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun v depth ambient)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Members := R.Roots → CCZPublicMembers depth

noncomputable def originalCCZOutsideSources (j : R.Roots) (node : CCZTreeNode depth) (i : R.Roots) :
    Finset (MagicSource depth) :=
  let done := R.originalCCZTreePrefix (R.literalForestNodeEquiv (j,node)).val i
  if i = j then cczLiveSources done \ node.childSources else cczLiveSources done

noncomputable def originalCCZOutsideSupplies (j : R.Roots) (node : CCZTreeNode depth) (i : R.Roots) :
    List (CCZTreeNode depth) :=
  if i = j then (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
  else R.originalCCZTreeRest (R.literalForestNodeEquiv (j,node)).val i

/-- A live triple lies outside the current original bank exactly when
it is not one of the current node's fourteen actual children. -/
theorem originalCCZOutsideSources_mem (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth)
    (i : R.Roots) (source : MagicSource depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    source ∈ R.originalCCZOutsideSources j node i ↔ source ∈ cczLiveSources (R.originalCCZTreePrefix k i) ∧
      ∀ r, (.inl (i,source.packet (member i) r) : R.OriginalCCZForestSlot lam C) ∈
        R.OriginalCCZForestOutside member j node := by
  intro k
  by_cases hi : i = j
  · subst i
    simp only [originalCCZOutsideSources,if_true,Finset.mem_sdiff]
    constructor
    · rintro ⟨hLive,hUnused⟩
      exact ⟨hLive,fun r => (R.originalCCZForestOutside_atNode lam C member j node (source.packet (member j) r)).2
        (Or.inl ⟨source,Finset.mem_sdiff.mpr ⟨hLive,hUnused⟩,r,rfl⟩)⟩
    · rintro ⟨hLive,hKeep⟩
      refine ⟨hLive,fun h => ?_⟩
      obtain ⟨c,hc⟩ := CCZTreeNode.mem_childSources.mp h
      have hOutside := hKeep 0
      have he : source.packet (member j) 0 = node.childPacket (member j) c 0 :=
        (congrArg (MagicSource.packet (member j) 0) hc).symm.trans (node.childSource_packet (member j) c 0)
      exact hOutside.2 ⟨source.packet (member j) 0,Or.inr ⟨(c,0),he.symm⟩,rfl⟩
  · simp only [originalCCZOutsideSources,if_neg hi]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    intro r
    refine ⟨Or.inl ⟨source,h,r,rfl⟩,?_⟩
    rintro ⟨a,ha,e⟩
    exact hi (congrArg Prod.fst (Sum.inl.inj e))

/-- A future resource group is outside exactly when it is later than
the current node in its own tree or belongs to a different tree. -/
theorem originalCCZOutsideSupplies_mem (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth)
    (i : R.Roots) (n : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    n ∈ R.originalCCZOutsideSupplies j node i ↔ n ∈ R.originalCCZTreeRest k i ∧
      ∀ p : CCZNodeAuxPacket, (.inl (i,.inr (n,p)) : R.OriginalCCZForestSlot lam C) ∈
        R.OriginalCCZForestOutside member j node := by
  intro k
  by_cases hi : i = j
  · subst i
    simp only [originalCCZOutsideSupplies,if_true]
    rw [(R.treeRest_atNode j node).1]
    constructor
    · intro hn
      exact ⟨List.mem_cons_of_mem _ hn,fun p =>
        (R.originalCCZForestOutside_atNode lam C member j node (.inr (n,p))).2 (Or.inr ⟨n,hn,p,rfl⟩)⟩
    · rintro ⟨hn,hKeep⟩
      rcases List.mem_cons.mp hn with he|hn
      · let p := CCZNodeAuxPacket.outer 0 0
        subst n
        exact ((hKeep p).2 ⟨.inr (node,p),Or.inl ⟨p,rfl⟩,rfl⟩).elim
      · exact hn
  · simp only [originalCCZOutsideSupplies,if_neg hi]
    refine ⟨fun hn => ⟨hn,?_⟩,And.left⟩
    intro p
    refine ⟨Or.inr ⟨n,hn,p,rfl⟩,?_⟩
    rintro ⟨a,ha,e⟩
    exact hi (congrArg Prod.fst (Sum.inl.inj e))

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
