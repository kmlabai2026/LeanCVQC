import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureKet
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestMonotone

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Members := R.Roots → CCZPublicMembers depth
private abbrev Clear := R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Pads := R.OriginalCCZForestSlot lam C → Pad (Positions v)
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

/-- At the exact next original boundary only the newly retained magic
parent replaces the consumed children. The other physical packets
retain their old clear factors and the same pads. -/
theorem originalCCZForestPureKet_next_tree (member : R.Members)
    (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (old new : R.Pads (lam := lam) (C := C))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (parent : RegisterBasis v 3 → ℂ) (key : RegisterKeys v 3)
    (hPad : ∀ p ∈ R.OriginalCCZForestOutside (lam := lam) (C := C) member j node, new p = old p)
    (hParent : ∀ r, new (.inl (j,node.retainedPacket (member j) r)) = key r) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let column := R.originalCCZForestPaddedColumns member clear old j
    let next := Function.update clear j (Function.update (clear j) (.inr node) parent)
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let ext := R.originalCCZForestTreeExternalKet B hJobs k member gates reports hSlots clear old order fresh retired blank j
    let kept := originalPaddedChildColumn R.π key parent
    R.originalCCZForestPureKet B hJobs (k+1) member gates reports hSlots next new order fresh retired blank =
      P.originalArbitraryFrontier (member j) gates reports B.keyDigits hSlots
        (Function.update column (.inr node) kept) (done ++ [node]) tail (retired j) ext := by
  intro k P column next done tail ext kept
  have hOther (i : R.Roots) (hi : i ≠ j) (a : MagicSource depth) (ha : a ∈ cczLiveSources (R.originalCCZTreePrefix k i))
      (r : Fin 3) : (.inl (i,a.packet (member i) r) : R.OriginalCCZForestSlot lam C) ∈
        R.OriginalCCZForestOutside member j node := by
    refine ⟨Or.inl ⟨a,ha,r,rfl⟩,?_⟩
    rintro ⟨b,hb,he⟩
    exact hi (congrArg Prod.fst (Sum.inl.inj he))
  have hFresh (a : TargetOriginalFreshPacket lam C) : new (.inr a) = old (.inr a) :=
    hPad (.inr a) ⟨trivial,by rintro ⟨b,hb,he⟩; cases he⟩
  have hKey (i : R.Roots) (a : MagicSource depth)
      (h : ∀ r, (.inl (i,a.packet (member i) r) : R.OriginalCCZForestSlot lam C) ∈
        R.OriginalCCZForestOutside member j node) :
      (fun r => new (.inl (i,a.packet (member i) r))) = fun r => old (.inl (i,a.packet (member i) r)) :=
    funext fun r => hPad _ (h r)
  have hExt : R.originalCCZForestTreeExternalKet B hJobs (k+1) member gates reports hSlots next new order fresh retired blank j = ext := by
    funext x
    unfold ext originalCCZForestTreeExternalKet
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ j := by simpa using hi
      apply congrArg (· * retired i x)
      have hp := R.originalCCZTreePrefix_other hne node
      have ht : R.originalCCZTreeRest (k+1) i = R.originalCCZTreeRest k i := by
        unfold originalCCZTreeRest
        rw [hp]
      unfold originalCCZForestTreeKet originalArbitraryFrontier
      rw [hp,ht]
      apply congrArg (· * _)
      apply Finset.prod_congr rfl
      intro a ha
      simp only [originalArbitrarySourceColumn,originalCCZForestPaddedColumns,next,Function.update_of_ne hne]
      rw [hKey i a (hOther i hne a ha)]
    · apply congrArg (· * blank x)
      unfold originalCCZForestFreshKet
      simp only [hFresh]
  have hPrefix := (R.originalCCZTreePrefix_next node (j := j)).2
  have hOrder := (R.originalCCZTreePrefix_next node (j := j)).1
  have hTail := (R.treeRest_atNode j node).2
  have hColumn (a : MagicSource depth) (ha : a ∈ cczLiveSources (done ++ [node])) :
      R.originalCCZForestPaddedColumns member next new j a = Function.update column (.inr node) kept a := by
    rw [cczLiveSources_next hOrder] at ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simp only [originalCCZForestPaddedColumns,next,Function.update_self,kept]
      rw [show (fun r => new (.inl (j,MagicSource.packet (member j) r (.inr node)))) = key from funext hParent]
    · have hne : a ≠ .inr node := by
        intro he
        subst a
        have hd := (mem_cczLiveSources.mp (Finset.mem_sdiff.mp ha).1).1
        have hp := List.pairwise_append.mp (hOrder ▸ cczTreeNodeOrder_pairwise)
        exact (hp.2.2 node hd node List.mem_cons_self).1 rfl
      simp only [originalCCZForestPaddedColumns,next,Function.update_self,Function.update_of_ne hne,column]
      apply congrArg (fun k => originalPaddedChildColumn R.π k (clear j a))
      apply hKey
      intro r
      exact (R.originalCCZForestOutside_atNode lam C member j node (a.packet (member j) r)).2 (Or.inl ⟨a,ha,r,rfl⟩)
  rw [R.originalCCZForestPureKet_tree B hJobs (k+1) member gates reports hSlots next new order fresh retired blank j,
    hExt,hPrefix,hTail]
  funext x
  unfold originalArbitraryFrontier
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro a ha
  simp only [originalArbitrarySourceColumn,P,hColumn a ha]

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
