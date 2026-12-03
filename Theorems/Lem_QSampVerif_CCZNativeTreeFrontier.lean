import Theorems.Lem_QSampVerif_CCZNativePlacedNodeSpectator

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2500000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZTreeNode

variable {depth : ℕ}

private theorem eq_of_level_position {a b : CCZTreeNode depth}
    (hL : a.1.val = b.1.val) (hI : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨h,i⟩
  rcases b with ⟨k,j⟩
  have hk : h = k := Fin.ext hL
  subst k
  exact congrArg (Sigma.mk h) (Fin.ext hI)

/-- A concrete child packet has a unique parent, invocation and row.
This applies to selected leaves and to earlier internal survivors. -/
theorem childPacket_unique {a b : CCZTreeNode depth} (member : CCZPublicMembers depth)
    {i j : Fin 14} {r s : Fin 3} (he : a.childPacket member i r = b.childPacket member j s) :
    a = b ∧ i = j ∧ r = s := by
  by_cases ha : a.1.val+1 < depth <;> by_cases hb : b.1.val+1 < depth
  · rw [a.childPacket_node _ _ _ ha,b.childPacket_node _ _ _ hb] at he
    have hp := Sum.inr.inj he
    have hc := congrArg Prod.fst hp
    have hL := congrArg (fun n : CCZTreeNode depth => n.1.val) hc
    change a.1.val+1 = b.1.val+1 at hL
    have hI := congrArg (fun n : CCZTreeNode depth => n.2.val) hc
    change (a.childPosition i).val = (b.childPosition j).val at hI
    rw [a.childPosition_val i,b.childPosition_val j] at hI
    have hEq : a = b := eq_of_level_position (by omega)
      (by have := i.isLt; have := j.isLt; omega)
    subst b
    have hi : i = j := a.childNode_injective ha hc
    subst j
    exact ⟨rfl,rfl,CCZNodeAuxPacket.retained_injective _ (congrArg Prod.snd hp)⟩
  · rw [a.childPacket_node _ _ _ ha,b.childPacket_leaf _ _ _ (by have := b.1.isLt; omega)] at he
    cases he
  · rw [a.childPacket_leaf _ _ _ (by have := a.1.isLt; omega),b.childPacket_node _ _ _ hb] at he
    cases he
  · have ha' : a.1.val+1 = depth := by have := a.1.isLt; omega
    have hb' : b.1.val+1 = depth := by have := b.1.isLt; omega
    rw [a.childPacket_leaf _ _ _ ha',b.childPacket_leaf _ _ _ hb'] at he
    have hp := Sum.inl.inj he
    have hI := congrArg (fun p : Fin (14^depth) × Fin 3 => p.1.val) hp
    change (a.childPosition i).val = (b.childPosition j).val at hI
    rw [a.childPosition_val i,b.childPosition_val j] at hI
    exact ⟨eq_of_level_position (by omega) (by have := i.isLt; have := j.isLt; omega),
      Fin.ext (by have := i.isLt; have := j.isLt; omega),congrArg Prod.snd hp⟩

/-- All original owned auxiliaries and all child packets touched at this
node. The set deliberately includes unopened alternative members. -/
def honestNodePackets (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Set (CCZTreePacket depth) :=
  Set.range (fun a : CCZNodeAuxPacket => (Sum.inr (node,a) : CCZTreePacket depth)) ∪
  Set.range (fun t : Fin 14 × Fin 3 => node.childPacket member t.1 t.2)

/-- Addresses retired by a completed node. Only its three original
retained endpoints can appear as a live input of a later node. -/
def retiredNodePackets (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Set (CCZTreePacket depth) :=
  node.honestNodePackets member \ Set.range (node.retainedPacket member)

private theorem childPacket_eq_owner {a b : CCZTreeNode depth} {d : CCZNodeAuxPacket}
    (member : CCZPublicMembers depth) {i : Fin 14} {r : Fin 3}
    (h : a.childPacket member i r = .inr (b,d)) :
    b.1.val = a.1.val+1 ∧ a.childPacket member i r ∈ Set.range (b.retainedPacket member) := by
  by_cases ha : a.1.val+1 < depth
  · have he := (a.childPacket_node member i r ha).symm.trans h
    have hb : a.childNode i ha = b := congrArg Prod.fst (Sum.inr.inj he)
    exact ⟨congrArg (fun n : CCZTreeNode depth => n.1.val) hb.symm,
      ⟨r,by rw [a.childPacket_node _ _ _ ha,hb]⟩⟩
  · rw [a.childPacket_leaf _ _ _ (by have := a.1.isLt; omega)] at h
    cases h

/-- Earlier retired measurement and residue coordinates are disjoint from a
later entire node, including its specific children and both member banks. -/
theorem retiredNodePackets_disjoint_later {a b : CCZTreeNode depth}
    (member : CCZPublicMembers depth) (hne : a ≠ b) (hOrder : b.1 ≤ a.1) :
    Disjoint (a.retiredNodePackets member) (b.honestNodePackets member) := by
  rw [Set.disjoint_left]
  rintro packet ⟨ha,hn⟩ hb
  rcases ha with ⟨u,hu⟩ | ⟨⟨i,r⟩,hi⟩ <;> rcases hb with ⟨w,hw⟩ | ⟨⟨j,s⟩,hj⟩
  · exact hne (congrArg Prod.fst (Sum.inr.inj (hu.trans hw.symm)))
  · exact hn (hj ▸ (childPacket_eq_owner member (hj.trans hu.symm)).2)
  · have hh := (childPacket_eq_owner member (hi.trans hw.symm)).1
    change b.1.val ≤ a.1.val at hOrder
    omega
  · exact hne (childPacket_unique member (hi.trans hj.symm)).1

/-- The actual bottom-up chronology respects disjointness from every
previous node's retired coordinates. -/
theorem cczTreeNodeOrder_retired_disjoint (member : CCZPublicMembers depth) :
    (cczTreeNodeOrder depth).Pairwise (fun a b => Disjoint (a.retiredNodePackets member) (b.honestNodePackets member)) := by
  exact ((cczTreeNodeOrder_nodup depth).and (cczTreeNodeOrder_bottomUp depth)).imp
    (fun h => retiredNodePackets_disjoint_later member h.1 h.2)

end CCZTreeNode

end QSampVerif.TriorthogonalCCZ
