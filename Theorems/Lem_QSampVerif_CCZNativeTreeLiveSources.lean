import Theorems.Lem_QSampVerif_CCZNativeTreeInputFactor

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2350000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation
open scoped Classical

/-- A selected leaf or an earlier retained decoded triple, identified by
its original public address. -/
abbrev MagicSource (depth : ℕ) := Fin (14^depth) ⊕ CCZTreeNode depth

namespace MagicSource

variable {depth : ℕ}

def packet (member : CCZPublicMembers depth) (r : Fin 3) : MagicSource depth → CCZTreePacket depth
  | .inl i => .inl (i,r)
  | .inr node => node.retainedPacket member r

theorem packet_injective (member : CCZPublicMembers depth) (r : Fin 3) :
    Function.Injective (packet member r) := by
  intro a b h
  cases a <;> cases b
  · exact congrArg Sum.inl (congrArg Prod.fst (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj h))

end MagicSource

namespace CCZTreeNode

variable {depth : ℕ}

def childSource (node : CCZTreeNode depth) (i : Fin 14) : MagicSource depth :=
  if h : node.1.val+1 < depth then .inr (node.childNode i h)
  else .inl (node.childLeaf i (by have := node.1.isLt; omega))

theorem childSource_packet (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3) :
    (node.childSource i).packet member r = node.childPacket member i r := by
  by_cases h : node.1.val+1 < depth
  · simp only [childSource,dif_pos h,MagicSource.packet,node.childPacket_node member i r h]
  · have he : node.1.val+1 = depth := by have := node.1.isLt; omega
    simp only [childSource,dif_neg h,MagicSource.packet,node.childPacket_leaf member i r he]

theorem childSource_unique {a b : CCZTreeNode depth} {i j : Fin 14} (h : a.childSource i = b.childSource j) :
    a = b ∧ i = j := by
  let member : CCZPublicMembers depth := fun _ _ _ => false
  have he := congrArg (MagicSource.packet member 0) h
  rw [a.childSource_packet member i 0,b.childSource_packet member j 0] at he
  have eq := childPacket_unique member he
  exact ⟨eq.1,eq.2.1⟩

def childSourceEmbedding (node : CCZTreeNode depth) : Fin 14 ↪ MagicSource depth :=
  ⟨node.childSource,fun _ _ h => (childSource_unique h).2⟩

/-- All fourteen original addresses in the input roster of this node. -/
def childSources (node : CCZTreeNode depth) : Finset (MagicSource depth) :=
  Finset.univ.map node.childSourceEmbedding

theorem mem_childSources {node : CCZTreeNode depth} {s : MagicSource depth} :
    s ∈ node.childSources ↔ ∃ i, node.childSource i = s := by
  rw [childSources,Finset.mem_map]
  change (∃ i : Fin 14, i ∈ Finset.univ ∧ node.childSource i = s) ↔ _
  simp

theorem self_not_mem_childSources (node : CCZTreeNode depth) :
    Sum.inr node ∉ node.childSources := by
  intro hs
  obtain ⟨i,hi⟩ := mem_childSources.mp hs
  unfold childSource at hi
  split at hi
  · have e := congrArg (fun n : CCZTreeNode depth => n.1.val) (Sum.inr.inj hi)
    change node.1.val+1 = node.1.val at e
    omega
  · cases hi

theorem childInternal_level {a b : CCZTreeNode depth} {i : Fin 14}
    (h : a.childSource i = Sum.inr b) : b.1.val = a.1.val+1 := by
  unfold childSource at h
  split at h
  · exact congrArg (fun n : CCZTreeNode depth => n.1.val) (Sum.inr.inj h).symm
  · cases h

theorem magicSource_off_node {node : CCZTreeNode depth} (member : CCZPublicMembers depth)
    {s : MagicSource depth} (hne : s ≠ .inr node) (hn : s ∉ node.childSources) (r : Fin 3) :
    s.packet member r ∉ node.honestNodePackets member := by
  intro he
  rcases he with ⟨a,ha⟩ | ⟨⟨i,t⟩,ht⟩
  · rcases s with l | q
    · cases ha
    · exact hne (congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj ha)).symm)
  · change node.childPacket member i t = s.packet member r at ht
    have hrt : t = r := by
      rcases hChild : node.childSource i with l | d <;> rcases s with k | p
      all_goals rw [← node.childSource_packet member i t,hChild] at ht
      · exact congrArg Prod.snd (Sum.inl.inj ht)
      · cases ht
      · cases ht
      · have hp := Sum.inr.inj ht
        have hdp := congrArg Prod.fst hp
        change d = p at hdp
        subst p
        exact CCZNodeAuxPacket.retained_injective _ (congrArg Prod.snd hp)
    subst t
    rw [← node.childSource_packet member i r] at ht
    exact hn (mem_childSources.mpr ⟨i,MagicSource.packet_injective member r ht⟩)

theorem later_owned_not_mem {a b : CCZTreeNode depth} (member : CCZPublicMembers depth) (hne : a ≠ b)
    (hDepth : b.1 ≤ a.1) (r : CCZNodeAuxPacket) :
    Sum.inr (b,r) ∉ a.honestNodePackets member := by
  intro he
  rcases he with ⟨t,ht⟩ | ⟨⟨i,s⟩,hi⟩
  · exact hne (congrArg Prod.fst (Sum.inr.inj ht))
  · change a.childPacket member i s = Sum.inr (b,r) at hi
    rw [← a.childSource_packet member i s] at hi
    have hs : a.childSource i = Sum.inr b := by
      rcases hC : a.childSource i with l | p
      · rw [hC] at hi
        cases hi
      · rw [hC] at hi
        exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj hi))
    have hd := childInternal_level hs
    change b.1.val ≤ a.1.val at hDepth
    omega

end CCZTreeNode

/-- The exact live magic origins after a verified bottom-up prefix. Each
source has been initialized or output once and has yet to be consumed. -/
noncomputable def cczLiveSources {depth : ℕ} (done : List (CCZTreeNode depth)) :
    Finset (MagicSource depth) :=
  Finset.univ.filter (fun s =>
    (match s with | .inl _ => True | .inr p => p ∈ done) ∧ ∀ p ∈ done, s ∉ p.childSources)

theorem mem_cczLiveSources {depth : ℕ} {done : List (CCZTreeNode depth)} {s : MagicSource depth} :
    s ∈ cczLiveSources done ↔
      (match s with | .inl _ => True | .inr p => p ∈ done) ∧ ∀ p ∈ done, s ∉ p.childSources := by
  simp [cczLiveSources]

theorem cczTreeNodeOrder_pairwise {depth : ℕ} :
    (cczTreeNodeOrder depth).Pairwise (fun a b => a ≠ b ∧ b.1 ≤ a.1) :=
  (cczTreeNodeOrder_nodup depth).and (cczTreeNodeOrder_bottomUp depth)

/-- All internal children already occur in the actual completed list at
the start of the node's 154-command interval. -/
theorem cczLiveSources_contains_children {depth : ℕ} {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    node.childSources ⊆ cczLiveSources done := by
  have pair := hOrder ▸ (cczTreeNodeOrder_pairwise (depth:=depth))
  have hPair := List.pairwise_append.mp pair
  have hBefore (p : CCZTreeNode depth) (hp : p ∈ done) : p ≠ node := (hPair.2.2 p hp node (by simp)).1
  intro s hs
  obtain ⟨i,hi⟩ := CCZTreeNode.mem_childSources.mp hs
  refine mem_cczLiveSources.mpr ⟨?_,?_⟩
  · rcases s with l | p
    · exact trivial
    · have hDepth := CCZTreeNode.childInternal_level hi
      have he := cczTreeNodeOrder_mem p
      rw [hOrder,List.mem_append,List.mem_cons] at he
      rcases he with hd | (hp | hf)
      · exact hd
      · subst p
        omega
      · have hd := ((List.pairwise_cons.mp hPair.2.1).1 p hf).2
        change p.1.val ≤ node.1.val at hd
        omega
  · intro p hp hm
    obtain ⟨j,hj⟩ := CCZTreeNode.mem_childSources.mp hm
    exact hBefore p hp (CCZTreeNode.childSource_unique (hj.trans hi.symm)).1

/-- Exactly the fourteen used sources leave the live frontier and one
retained triple at the newly executed address enters. -/
theorem cczLiveSources_next {depth : ℕ} {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    cczLiveSources (done ++ [node]) = insert (.inr node) (cczLiveSources done \ node.childSources) := by
  have hp := List.pairwise_append.mp (hOrder ▸ (cczTreeNodeOrder_pairwise (depth:=depth)))
  have hOwn (p : CCZTreeNode depth) (hm : p ∈ done) : Sum.inr node ∉ p.childSources := by
    intro he
    obtain ⟨i,hi⟩ := CCZTreeNode.mem_childSources.mp he
    have hDepth := CCZTreeNode.childInternal_level hi
    have hEarlier := (hp.2.2 p hm node (by simp)).2
    change node.1.val ≤ p.1.val at hEarlier
    omega
  ext s
  rw [mem_cczLiveSources,Finset.mem_insert,Finset.mem_sdiff,mem_cczLiveSources]
  have hUnused : (∀ p ∈ done ++ [node], s ∉ p.childSources) ↔
      (∀ p ∈ done, s ∉ p.childSources) ∧ s ∉ node.childSources := by
    constructor
    · intro h
      exact ⟨fun p hp => h p (List.mem_append_left _ hp),h node (by simp)⟩
    · rintro ⟨hPast,hNow⟩ p hp
      rw [List.mem_append,List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hPast p hp
      · exact hNow
  rw [hUnused]
  by_cases hs : s = Sum.inr node
  · subst s
    exact ⟨fun _ => Or.inl rfl,fun _ => ⟨List.mem_append_right _ (by simp),hOwn,node.self_not_mem_childSources⟩⟩
  · rw [or_iff_right hs]
    rcases s with s | p
    · tauto
    · have hne : p ≠ node := fun e => hs (congrArg Sum.inr e)
      simp only [List.mem_append,List.mem_singleton,hne,or_false]
      tauto

end QSampVerif.TriorthogonalCCZ
