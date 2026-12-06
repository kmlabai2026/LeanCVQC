import Theorems.Lem_QSampVerif_CCZNativeTreeLiveSources

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7200

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

private def originalActiveSourcePackets {depth : ℕ} (member : CCZPublicMembers depth)
    (sources : Finset (MagicSource depth)) : Set (CCZTreePacket depth) :=
  {p | ∃ a ∈ sources, ∃ r, a.packet member r = p}

private def originalFutureSupplyPackets {depth : ℕ} (future : List (CCZTreeNode depth)) : Set (CCZTreePacket depth) :=
  {p | ∃ node ∈ future, ∃ a : CCZNodeAuxPacket, Sum.inr (node,a) = p}

/-- Every still-live original packet of the physical tree, including
all the supplies prepared at its future nodes. -/
noncomputable def originalCCZFrontierPackets {depth : ℕ} (member : CCZPublicMembers depth)
    (done future : List (CCZTreeNode depth)) : Set (CCZTreePacket depth) :=
  originalActiveSourcePackets member (cczLiveSources done) ∪ originalFutureSupplyPackets future

/-- The original packet set outside the next node's complete physical bank. -/
noncomputable def originalCCZOutsidePackets {depth : ℕ} (member : CCZPublicMembers depth)
    (done future : List (CCZTreeNode depth)) (node : CCZTreeNode depth) : Set (CCZTreePacket depth) :=
  originalActiveSourcePackets member (cczLiveSources done \ node.childSources) ∪ originalFutureSupplyPackets future

private theorem sourcePackets_split {depth : ℕ} (member : CCZPublicMembers depth)
    {a b : Finset (MagicSource depth)} (h : b ⊆ a) :
    originalActiveSourcePackets member a =
      originalActiveSourcePackets member b ∪ originalActiveSourcePackets member (a \ b) := by
  ext p
  constructor
  · rintro ⟨s,hs,r,hr⟩
    by_cases hb : s ∈ b
    · exact Or.inl ⟨s,hb,r,hr⟩
    · exact Or.inr ⟨s,Finset.mem_sdiff.mpr ⟨hs,hb⟩,r,hr⟩
  · rintro (⟨s,hs,r,hr⟩|⟨s,hs,r,hr⟩)
    · exact ⟨s,h hs,r,hr⟩
    · exact ⟨s,(Finset.mem_sdiff.mp hs).1,r,hr⟩

private theorem originalChildPackets_eq {depth : ℕ} (member : CCZPublicMembers depth) (node : CCZTreeNode depth) :
    originalActiveSourcePackets member node.childSources =
      Set.range (fun a : Fin 14 × Fin 3 => node.childPacket member a.1 a.2) := by
  ext p
  constructor
  · rintro ⟨s,hs,r,hr⟩
    obtain ⟨i,hi⟩ := CCZTreeNode.mem_childSources.mp hs
    exact ⟨(i,r),(node.childSource_packet member i r).symm.trans ((congrArg (MagicSource.packet member r) hi).trans hr)⟩
  · rintro ⟨⟨i,r⟩,h⟩
    exact ⟨node.childSource i,CCZTreeNode.mem_childSources.mpr ⟨i,rfl⟩,r,(node.childSource_packet member i r).trans h⟩

private theorem originalSourcePackets_parent {depth : ℕ} (member : CCZPublicMembers depth)
    (node : CCZTreeNode depth) (s : Finset (MagicSource depth)) :
    originalActiveSourcePackets member (insert (.inr node) s) =
      Set.range (node.retainedPacket member) ∪ originalActiveSourcePackets member s := by
  ext p
  constructor
  · rintro ⟨u,hu,r,h⟩
    rcases Finset.mem_insert.mp hu with h'|h'
    · subst u
      exact Or.inl ⟨r,h⟩
    · exact Or.inr ⟨u,h',r,h⟩
  · rintro (⟨r,h⟩|⟨u,hu,r,h⟩)
    · exact ⟨.inr node,Finset.mem_insert_self _ _,r,h⟩
    · exact ⟨u,Finset.mem_insert_of_mem hu,r,h⟩

/-- The original current full bank and the carried outside live packets
partition the physical frontier before the same original node. -/
theorem originalCCZFrontierPackets_cut {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    originalCCZFrontierPackets member done (node :: future) =
      node.honestNodePackets member ∪ originalCCZOutsidePackets member done future node := by
  have hOwned : originalFutureSupplyPackets (node :: future) =
      Set.range (fun a : CCZNodeAuxPacket => (Sum.inr (node,a) : CCZTreePacket depth)) ∪ originalFutureSupplyPackets future := by
    ext p
    constructor
    · rintro ⟨p',hp',a,h⟩
      rcases List.mem_cons.mp hp' with hp'|hp'
      · subst p'
        exact Or.inl ⟨a,h⟩
      · exact Or.inr ⟨p',hp',a,h⟩
    · rintro (⟨a,h⟩|⟨p',hp',a,h⟩)
      · exact ⟨node,List.mem_cons_self,_ ,h⟩
      · exact ⟨p',List.mem_cons_of_mem _ hp',a,h⟩
  unfold originalCCZFrontierPackets originalCCZOutsidePackets CCZTreeNode.honestNodePackets
  rw [sourcePackets_split member (cczLiveSources_contains_children hOrder),originalChildPackets_eq,hOwned]
  ext p
  simp only [Set.mem_union]
  tauto

/-- After the original node, the same outside packet set remains
active along with exactly its three surviving parent packets. -/
theorem originalCCZFrontierPackets_next {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    originalCCZFrontierPackets member (done ++ [node]) future =
      Set.range (node.retainedPacket member) ∪ originalCCZOutsidePackets member done future node := by
  unfold originalCCZFrontierPackets originalCCZOutsidePackets
  rw [cczLiveSources_next hOrder,originalSourcePackets_parent,Set.union_assoc]

/-- No live carried packet at a node lies in its original complete
physical bank. Both future supplies and unused live origins are
covered. -/
theorem originalCCZOutsidePackets_disjoint {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    Disjoint (originalCCZOutsidePackets member done future node) (node.honestNodePackets member) := by
  have hPair := List.pairwise_append.mp (hOrder ▸ (cczTreeNodeOrder_pairwise (depth := depth)))
  rw [Set.disjoint_left]
  intro p hp hNode
  rcases hp with ⟨s,hs,r,he⟩ | ⟨n,hn,a,he⟩
  · subst p
    obtain ⟨hLive,hOff⟩ := Finset.mem_sdiff.mp hs
    apply CCZTreeNode.magicSource_off_node member _ hOff r hNode
    intro he
    subst s
    exact (hPair.2.2 node (mem_cczLiveSources.mp hLive).1 node (by simp)).1 rfl
  · subst p
    obtain ⟨hne,hLate⟩ := (List.pairwise_cons.mp hPair.2.1).1 n hn
    exact CCZTreeNode.later_owned_not_mem member hne hLate a hNode

end QSampVerif.TriorthogonalCCZ
