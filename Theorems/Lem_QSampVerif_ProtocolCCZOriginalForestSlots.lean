import Theorems.Lem_QSampVerif_ProtocolCCZForestFrontier
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPadTape
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierPacketSet

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 9200

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
  (R : NativeCCZRun v depth ambient)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length

/-- The common packet coordinates of the original magic forest and
the fresh target packets, before any retained pad is consumed. -/
abbrev OriginalCCZForestSlot (lam : ℕ) (C : TargetCircuit) :=
  (R.Roots × CCZTreePacket depth) ⊕ TargetOriginalFreshPacket lam C

def originalCCZTreeRest (past : ℕ) (j : R.Roots) : List (CCZTreeNode depth) :=
  (cczTreeNodeOrder depth).drop (R.originalCCZTreePrefix past j).length

/-- At a genuine forest boundary all target-fresh packets remain
unopened, while each CCZ interval contributes just its live triples
and its future original auxiliary packets. -/
noncomputable def originalCCZForestSlots (lam : ℕ) (C : TargetCircuit) (past : ℕ)
    (member : R.Roots → CCZPublicMembers depth) : Set (R.OriginalCCZForestSlot lam C) :=
  {p | match p with
    | .inl (j,a) => a ∈ originalCCZFrontierPackets (member j) (R.originalCCZTreePrefix past j) (R.originalCCZTreeRest past j)
    | .inr _ => True}

def originalCCZForestNodeSlots (lam : ℕ) (C : TargetCircuit)
    (j : R.Roots) (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Set (R.OriginalCCZForestSlot lam C) :=
  {p | ∃ a ∈ node.honestNodePackets member, p = .inl (j,a)}

def originalCCZForestParentSlots (lam : ℕ) (C : TargetCircuit)
    (j : R.Roots) (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Set (R.OriginalCCZForestSlot lam C) :=
  Set.range (fun r => .inl (j,node.retainedPacket member r))

/-- The original start cut uses the entire literal forest pad tape. -/
theorem originalCCZForestSlots_zero (lam : ℕ) (C : TargetCircuit) (member : R.Roots → CCZPublicMembers depth) :
    R.originalCCZForestSlots lam C 0 member = Set.univ := by
  ext p
  refine ⟨fun _ => trivial,fun _ => ?_⟩
  have hPrefix (j : R.Roots) : R.originalCCZTreePrefix 0 j = [] := by simp [originalCCZTreePrefix]
  have hRest (j : R.Roots) : R.originalCCZTreeRest 0 j = cczTreeNodeOrder depth := by
    rw [originalCCZTreeRest,hPrefix,List.length_nil,List.drop_zero]
  rcases p with ⟨j,⟨leaf,r⟩|⟨node,a⟩⟩|p
  · change (Sum.inl (leaf,r) : CCZTreePacket depth) ∈
      originalCCZFrontierPackets (member j) (R.originalCCZTreePrefix 0 j) (R.originalCCZTreeRest 0 j)
    rw [hPrefix,hRest]
    exact Or.inl ⟨.inl leaf,mem_cczLiveSources.mpr ⟨trivial,fun _ h => False.elim (List.not_mem_nil h)⟩,r,rfl⟩
  · change (Sum.inr (node,a) : CCZTreePacket depth) ∈
      originalCCZFrontierPackets (member j) (R.originalCCZTreePrefix 0 j) (R.originalCCZTreeRest 0 j)
    rw [hRest]
    exact Or.inr ⟨node,cczTreeNodeOrder_mem node,a,rfl⟩
  · exact trivial

theorem treeRest_atNode (j : R.Roots) (n : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,n)).val
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal n).val+1)
    R.originalCCZTreeRest k j = n :: tail ∧ R.originalCCZTreeRest (k+1) j = tail := by
  intro k tail
  let i := (cczTreeNodeOrdinal n).val
  have hi : i < (cczTreeNodeOrder depth).length :=
    (cczTreeNodeOrdinal n).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
  have hOffset : k = j.val*cczDistillationNodes depth+i := R.literalForestNodeEquiv_val j n
  have hCount : (R.originalCCZTreePrefix k j).length = i := by
    unfold originalCCZTreePrefix
    rw [hOffset,Nat.add_sub_cancel_left,List.length_take,min_eq_left hi.le]
  constructor
  · unfold originalCCZTreeRest
    rw [hCount,List.drop_eq_getElem_cons hi,cczTreeNodeOrdinal_at]
  · unfold originalCCZTreeRest
    rw [(R.originalCCZTreePrefix_next n (j := j)).2,List.length_append,List.length_singleton,hCount]

theorem originalCCZForestSlots_local (lam : ℕ) (C : TargetCircuit)
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let outside := originalCCZOutsidePackets (member j) done tail node
    (∀ a, Sum.inl (j,a) ∈ R.originalCCZForestSlots lam C k member ↔
      a ∈ node.honestNodePackets (member j) ∪ outside) ∧
    (∀ a, Sum.inl (j,a) ∈ R.originalCCZForestSlots lam C (k+1) member ↔
      a ∈ Set.range (node.retainedPacket (member j)) ∪ outside) ∧
    Disjoint outside (node.honestNodePackets (member j)) := by
  intro k done tail outside
  obtain ⟨hOrder,hPrefix⟩ := R.originalCCZTreePrefix_next node (j := j)
  obtain ⟨hRest,hRestNext⟩ := R.treeRest_atNode j node
  refine ⟨?_,?_,originalCCZOutsidePackets_disjoint (member j) hOrder⟩
  · intro a
    change a ∈ originalCCZFrontierPackets (member j) done (R.originalCCZTreeRest k j) ↔ _
    rw [hRest,originalCCZFrontierPackets_cut (member j) hOrder]
  · intro a
    change a ∈ originalCCZFrontierPackets (member j) (R.originalCCZTreePrefix (k+1) j)
      (R.originalCCZTreeRest (k+1) j) ↔ _
    rw [hRestNext,hPrefix,originalCCZFrontierPackets_next (member j) hOrder]

/-- A complete original node bank is part of the exact current
forest, including every unused prepared alternative. -/
theorem originalCCZForestSlots_containsNode (lam : ℕ) (C : TargetCircuit)
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    R.originalCCZForestNodeSlots lam C j node (member j) ⊆
      R.originalCCZForestSlots lam C (R.literalForestNodeEquiv (j,node)).val member := by
  rintro p ⟨a,ha,rfl⟩
  exact ((R.originalCCZForestSlots_local lam C member j node).1 a).2 (Or.inl ha)

/-- The next forest replaces the original complete node bank by its
three original parent packets and carries the very same outside set. -/
theorem originalCCZForestSlots_next (lam : ℕ) (C : TargetCircuit)
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let live := R.originalCCZForestSlots lam C k member
    let bank := R.originalCCZForestNodeSlots lam C j node (member j)
    R.originalCCZForestSlots lam C (k+1) member =
      R.originalCCZForestParentSlots lam C j node (member j) ∪ (live \ bank) := by
  intro k live bank
  obtain ⟨hCurrent,hNext,hApart⟩ := R.originalCCZForestSlots_local lam C member j node
  ext p
  rcases p with ⟨q,a⟩ | a
  · by_cases h : q = j
    · subst q
      have hBank : Sum.inl (j,a) ∈ bank ↔ a ∈ node.honestNodePackets (member j) := by
        constructor
        · rintro ⟨b,hb,he⟩
          have hab : a = b := congrArg Prod.snd (Sum.inl.inj he)
          exact hab.symm ▸ hb
        · intro ha
          exact ⟨a,ha,rfl⟩
      have hParent : Sum.inl (j,a) ∈ R.originalCCZForestParentSlots lam C j node (member j) ↔
          a ∈ Set.range (node.retainedPacket (member j)) := by
        constructor
        · rintro ⟨r,hr⟩
          exact ⟨r,congrArg Prod.snd (Sum.inl.inj hr)⟩
        · rintro ⟨r,hr⟩
          exact ⟨r,congrArg (fun b => Sum.inl (j,b)) hr⟩
      rw [Set.mem_union,Set.mem_sdiff,hNext,hParent,hCurrent,hBank,Set.mem_union,Set.mem_union]
      have hd := (Set.disjoint_left.mp hApart) (a := a)
      tauto
    · have hBank : Sum.inl (q,a) ∉ bank := by
        rintro ⟨b,_,he⟩
        exact h (congrArg Prod.fst (Sum.inl.inj he))
      have hParent : Sum.inl (q,a) ∉ R.originalCCZForestParentSlots lam C j node (member j) := by
        rintro ⟨r,hr⟩
        exact h (congrArg Prod.fst (Sum.inl.inj hr)).symm
      have hp := R.originalCCZTreePrefix_other h node
      have hr : R.originalCCZTreeRest (k+1) q = R.originalCCZTreeRest k q := by
        unfold originalCCZTreeRest
        rw [hp]
      rw [Set.mem_union,Set.mem_sdiff]
      simp only [hParent,hBank,not_false_eq_true,and_true,false_or]
      change a ∈ originalCCZFrontierPackets (member q) (R.originalCCZTreePrefix (k+1) q) (R.originalCCZTreeRest (k+1) q) ↔
        a ∈ originalCCZFrontierPackets (member q) (R.originalCCZTreePrefix k q) (R.originalCCZTreeRest k q)
      rw [hp,hr]
  · constructor
    · intro _
      exact Or.inr ⟨trivial,by rintro ⟨_,_,h⟩; cases h⟩
    · intro _
      exact trivial

theorem originalCCZTreeRest_disjointPrefix (past : ℕ) (j : R.Roots) :
    List.Disjoint (R.originalCCZTreePrefix past j) (R.originalCCZTreeRest past j) := by
  let rows := cczTreeNodeOrder depth
  let k := past-j.val*cczDistillationNodes depth
  have hTake : rows.take (rows.take k).length = rows.take k := by
    rw [List.length_take]
    by_cases h : k ≤ rows.length
    · rw [min_eq_left h]
    · have hh := Nat.le_of_not_ge h
      rw [min_eq_right hh,List.take_of_length_le hh,List.take_of_length_le le_rfl]
  have hOrder : rows = R.originalCCZTreePrefix past j ++ R.originalCCZTreeRest past j := by
    change rows = rows.take k ++ rows.drop (rows.take k).length
    exact (List.take_append_drop (rows.take k).length rows).symm.trans (congrArg (· ++ rows.drop (rows.take k).length) hTake)
  have hn : rows.Nodup := cczTreeNodeOrder_nodup depth
  intro a ha hb
  exact (List.nodup_append.mp (hOrder ▸ hn)).2.2 a ha a hb rfl

/-- The restriction of the whole-forest exterior to its active tree is
exactly the unmeasured local group set of that original node. -/
theorem originalCCZForestOutside_atNode (lam : ℕ) (C : TargetCircuit)
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) (a : CCZTreePacket depth) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    Sum.inl (j,a) ∈ R.originalCCZForestSlots lam C k member \ R.originalCCZForestNodeSlots lam C j node (member j) ↔
      a ∈ originalCCZOutsidePackets (member j) done tail node := by
  intro k done tail
  have hBank : Sum.inl (j,a) ∈ R.originalCCZForestNodeSlots lam C j node (member j) ↔
      a ∈ node.honestNodePackets (member j) := by
    constructor
    · rintro ⟨b,hb,he⟩
      have hab : a = b := congrArg Prod.snd (Sum.inl.inj he)
      exact hab.symm ▸ hb
    · intro ha
      exact ⟨a,ha,rfl⟩
  obtain ⟨hCurrent,_,hApart⟩ := R.originalCCZForestSlots_local lam C member j node
  rw [Set.mem_sdiff,hBank,hCurrent,Set.mem_union]
  constructor
  · rintro ⟨ha|ha,hn⟩
    · exact (hn ha).elim
    · exact ha
  · intro ha
    exact ⟨Or.inr ha,Set.disjoint_left.mp hApart ha⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
