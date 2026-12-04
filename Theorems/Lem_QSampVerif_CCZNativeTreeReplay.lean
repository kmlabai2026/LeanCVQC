import Theorems.Lem_QSampVerif_CCZNativeTreeLiveSources

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v))
variable (R : ∀ node, HonestPlacedNodeReplay (v:=v) node member split tr π)
variable (leafKeys : Fin (14^depth) → RegisterKeys v 3)

def treeSourceKeys : MagicSource depth → RegisterKeys v 3
  | .inl i => leafKeys i
  | .inr node => (R node).final ∘ firstCandidateAddress

noncomputable def treeSourceColumn (s : MagicSource depth) : QState ambient := fun x =>
  authenticatedMagicColumn π (treeSourceKeys member split tr π R leafKeys s)
    (fun r => P.decoderPacketReport x (s.packet member r))

noncomputable def treeLiveAmplitude (done : List (CCZTreeNode depth)) (x : Qubits ambient) : ℂ :=
  ∏ s ∈ cczLiveSources done, P.treeSourceColumn member split tr π R leafKeys s x

noncomputable def treeFreshAmplitude (future : List (CCZTreeNode depth)) (x : Qubits ambient) : ℂ :=
  (future.map (fun n => P.honestPlacedNodeFresh n member split tr π (R n) x)).prod

def OutsideNodeAgree (node : CCZTreeNode depth) (x y : Qubits ambient) : Prop :=
  ∀ j, j ∉ P.honestNodeWires node member → x j = y j

noncomputable def outsideNodeLift (node : CCZTreeNode depth)
    (r : P.HonestOutsideNode node member) : Qubits ambient := fun j =>
  if h : j ∉ P.honestNodeWires node member then r ⟨j,h⟩ else false

theorem outsideNodeLift_agree (node : CCZTreeNode depth) (x : Qubits ambient) :
    P.OutsideNodeAgree member node (P.outsideNodeLift member node (P.outsideNodeWord node member x)) x := by
  intro j hj
  exact dif_pos hj

def TreeResidueSupported (done : List (CCZTreeNode depth)) (ρ : QState ambient) : Prop :=
  ∀ x y, (∀ p ∈ done, P.RetiredAgree p member x y) → ρ x = ρ y

def TreeExternal (η : QState ambient) : Prop :=
  ∀ node x y, P.OutsideNodeAgree member node x y → η x = η y

private theorem treeSourceColumn_outside (node : CCZTreeNode depth) (s : MagicSource depth)
    (hne : s ≠ .inr node) (hn : s ∉ node.childSources) {x y : Qubits ambient}
    (h : P.OutsideNodeAgree member node x y) :
    P.treeSourceColumn member split tr π R leafKeys s x = P.treeSourceColumn member split tr π R leafKeys s y := by
  unfold treeSourceColumn
  apply congrArg
  funext r p
  unfold decoderPacketReport
  apply congrArg packetBit
  apply h
  rintro ⟨a,j,ha,he⟩
  have hp := congrArg Prod.fst (P.place.injective he)
  change a = s.packet member r at hp
  subst a
  exact CCZTreeNode.magicSource_off_node member hne hn r ha

private theorem futureFresh_outside {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    {x y : Qubits ambient} (h : P.OutsideNodeAgree member node x y) :
    P.treeFreshAmplitude member split tr π R future x = P.treeFreshAmplitude member split tr π R future y := by
  have hLater := (List.pairwise_cons.mp (List.pairwise_append.mp
    (hOrder ▸ (cczTreeNodeOrder_pairwise (depth:=depth)))).2.1).1
  unfold treeFreshAmplitude
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  apply P.honestPlacedNodeFresh_owned_congr p member split tr π (R p)
  intro a j
  apply h
  rintro ⟨b,k,hb,he⟩
  have hpkt := congrArg Prod.fst (P.place.injective he)
  change b = Sum.inr (p,a) at hpkt
  subst b
  exact CCZTreeNode.later_owned_not_mem member (hLater p hp).1 (hLater p hp).2 a hb

private theorem priorResidue_outside {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    {ρ : QState ambient} (hρ : P.TreeResidueSupported member done ρ)
    {x y : Qubits ambient} (h : P.OutsideNodeAgree member node x y) :
    ρ x = ρ y := by
  have hBefore := (List.pairwise_append.mp
    (hOrder ▸ CCZTreeNode.cczTreeNodeOrder_retired_disjoint member)).2.2
  apply hρ
  intro earlier he packet j hp
  apply h
  exact P.place_retired_outside_later member (hBefore earlier he node (by simp)) hp j

noncomputable def honestTreeStep (node : CCZTreeNode depth) (ψ : QState ambient) : QState ambient :=
  P.projectPlacedNode node member split tr (R node).useRaw (R node).syndromeRaw (R node).decoderRaw ψ

/-- A strict chronological tree branch is a product of its current live
authenticated columns, remaining independently initialized resources, and
the retained residue and independently initialized external state. -/
noncomputable def treeFrontierState (done future : List (CCZTreeNode depth)) (ρ external : QState ambient) : QState ambient :=
  fun x => P.treeLiveAmplitude member split tr π R leafKeys done x *
    (P.treeFreshAmplitude member split tr π R future x * (ρ x * external x))

private theorem node_not_live_before {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) : Sum.inr node ∉ cczLiveSources done := by
  intro h
  have hd := (mem_cczLiveSources.mp h).1
  exact (List.pairwise_append.mp (hOrder ▸ (cczTreeNodeOrder_pairwise (depth:=depth)))).2.2
    node hd node (by simp) |>.1 rfl

/-- Split the incoming frontier into the current node's live children
and fresh packets, with the complementary physical state independent
of every wire in the node. -/
theorem honestTreeFrontier_nodeInput {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (hKeys : ∀ i, childInitialKeys node member split tr π (R node) i =
      treeSourceKeys member split tr π R leafKeys (node.childSource i))
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExternal : P.TreeExternal member external) :
    let outside : QState ambient := fun x =>
      (∏ s ∈ cczLiveSources done \ node.childSources, P.treeSourceColumn member split tr π R leafKeys s x) *
        (P.treeFreshAmplitude member split tr π R future x * (ρ x * external x))
    (∀ x y, P.OutsideNodeAgree member node x y → outside x = outside y) ∧
    P.treeFrontierState member split tr π R leafKeys done (node :: future) ρ external =
      P.honestPlacedNodeInput node member split tr π (R node) (outside ∘ P.outsideNodeLift member node) := by
  intro remainder
  let M (s : MagicSource depth) (x : Qubits ambient) := P.treeSourceColumn member split tr π R leafKeys s x
  let left := cczLiveSources done \ node.childSources
  have hNotNew := node_not_live_before hOrder
  have hRemainder {x y : Qubits ambient} (h : P.OutsideNodeAgree member node x y) :
      remainder x = remainder y := by
    have hL : (∏ s ∈ left, M s x) = ∏ s ∈ left, M s y := by
      apply Finset.prod_congr rfl
      intro s hs
      have ht := Finset.mem_sdiff.mp hs
      have hne : s ≠ Sum.inr node := fun he => hNotNew (he ▸ ht.1)
      exact P.treeSourceColumn_outside member split tr π R leafKeys node s hne ht.2 h
    unfold remainder
    rw [hL,P.futureFresh_outside member split tr π R hOrder h,P.priorResidue_outside member hOrder hρ h,hExternal node x y h]
  let background := remainder ∘ P.outsideNodeLift member node
  have hBackground (x : Qubits ambient) : background (P.outsideNodeWord node member x) = remainder x :=
    hRemainder (P.outsideNodeLift_agree member node x)
  have hChildren (x : Qubits ambient) :
      (∏ s ∈ node.childSources, M s x) = ∏ i, P.childInitialColumn node member split tr π (R node) i x := by
    rw [CCZTreeNode.childSources,Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    unfold M treeSourceColumn childInitialColumn
    change authenticatedMagicColumn π (treeSourceKeys member split tr π R leafKeys (node.childSource i))
      (fun r => P.decoderPacketReport x ((node.childSource i).packet member r)) = _
    simp only [CCZTreeNode.childSource_packet,hKeys i]
  refine ⟨fun _ _ => hRemainder,?_⟩
  change _ = P.honestPlacedNodeInput node member split tr π (R node) background
  funext x
  rw [P.honestPlacedNodeInput_factors node member split tr π (R node),hBackground]
  have hLive : P.treeLiveAmplitude member split tr π R leafKeys done x =
      (∏ s ∈ left, M s x) * (∏ i, P.childInitialColumn node member split tr π (R node) i x) := by
    rw [← hChildren]
    exact (Finset.prod_sdiff (cczLiveSources_contains_children hOrder)).symm
  unfold treeFrontierState
  rw [hLive]
  have hFresh : P.treeFreshAmplitude member split tr π R (node :: future) x =
      P.honestPlacedNodeFresh node member split tr π (R node) x * P.treeFreshAmplitude member split tr π R future x := rfl
  rw [hFresh]
  unfold remainder
  ac_rfl

/-- Advance the literal bottom-up tree by one complete 154-command block. -/
theorem honestTreeStep_frontier {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (hKeys : ∀ i, childInitialKeys node member split tr π (R node) i =
      treeSourceKeys member split tr π R leafKeys (node.childSource i))
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExternal : P.TreeExternal member external) :
    ∃ ρ', P.TreeResidueSupported member (done ++ [node]) ρ' ∧
      P.honestTreeStep member split tr π R node
        (P.treeFrontierState member split tr π R leafKeys done (node :: future) ρ external) =
      P.treeFrontierState member split tr π R leafKeys (done ++ [node]) future ρ' external := by
  let M (s : MagicSource depth) (x : Qubits ambient) := P.treeSourceColumn member split tr π R leafKeys s x
  let left := cczLiveSources done \ node.childSources
  let remainder (x : Qubits ambient) := (∏ s ∈ left, M s x) *
    (P.treeFreshAmplitude member split tr π R future x * (ρ x * external x))
  let background := remainder ∘ P.outsideNodeLift member node
  have hNotNew := node_not_live_before hOrder
  obtain ⟨hOutside,hIn⟩ := P.honestTreeFrontier_nodeInput member split tr π R leafKeys hOrder hKeys ρ external hρ hExternal
  change _ = P.honestPlacedNodeInput node member split tr π (R node) background at hIn
  have hBackground (x : Qubits ambient) : background (P.outsideNodeWord node member x) = remainder x :=
    hOutside _ _ (P.outsideNodeLift_agree member node x)
  obtain ⟨retired,hRetired,hOut⟩ := P.honestPlacedNode_factor node member split tr π (R node) background
  let ρ' : QState ambient := fun x => retired x * ρ x
  refine ⟨ρ',?_,?_⟩
  · intro x y h
    exact congrArg₂ (· * ·) (hRetired x y (h node (by simp))) (hρ x y (fun p hp => h p (List.mem_append_left _ hp)))
  · rw [hIn]
    unfold honestTreeStep
    rw [hOut]
    funext x
    rw [hBackground]
    have hLive : P.treeLiveAmplitude member split tr π R leafKeys (done ++ [node]) x =
        P.honestNodeKeptColumn node member split tr π (R node) x * ∏ s ∈ left, M s x := by
      unfold treeLiveAmplitude
      rw [cczLiveSources_next hOrder,Finset.prod_insert]
      · rfl
      · exact fun he => hNotNew (Finset.mem_sdiff.mp he).1
    unfold treeFrontierState
    rw [hLive]
    unfold ρ' remainder
    ac_rfl

/-- The output at an original public node boundary, composing the actual
physical commands in their checked bottom-up list. -/
noncomputable def honestTreePrefix (k : ℕ) (ψ : QState ambient) : QState ambient :=
  ((cczTreeNodeOrder depth).take k).foldl (fun ψ n => P.honestTreeStep member split tr π R n ψ) ψ

/-- The complete chronological branch retains an exact authenticated
frontier through every literal node, including every earlier raw report
and the physical scratch that remains correlated with that report. -/
theorem honestTreePrefix_frontier (external : QState ambient) (hExternal : P.TreeExternal member external)
    (hKeys : ∀ n i, childInitialKeys n member split tr π (R n) i =
      treeSourceKeys member split tr π R leafKeys (n.childSource i))
    (k : ℕ) (hk : k ≤ (cczTreeNodeOrder depth).length) :
    let order := cczTreeNodeOrder depth
    let initial := P.treeFrontierState member split tr π R leafKeys [] order (fun _ => 1) external
    ∃ ρ, P.TreeResidueSupported member (order.take k) ρ ∧
      P.honestTreePrefix member split tr π R k initial =
        P.treeFrontierState member split tr π R leafKeys (order.take k) (order.drop k) ρ external := by
  let order := cczTreeNodeOrder depth
  let initial := P.treeFrontierState member split tr π R leafKeys [] order (fun _ => 1) external
  change ∃ ρ, P.TreeResidueSupported member (order.take k) ρ ∧
      P.honestTreePrefix member split tr π R k initial =
        P.treeFrontierState member split tr π R leafKeys (order.take k) (order.drop k) ρ external
  induction k with
  | zero => exact ⟨fun _ => 1,fun _ _ _ => rfl,rfl⟩
  | succ k ih =>
    have hlt : k < order.length := hk
    obtain ⟨ρ,hρ,hState⟩ := ih (Nat.le_of_lt hlt)
    let node := order[k]
    let past := order.take k
    let future := order.drop (k+1)
    have hDrop : order.drop k = node :: future := List.drop_eq_getElem_cons hlt
    have hTake : order.take (k+1) = past ++ [node] := List.take_succ_eq_append_getElem hlt
    have hOrder : cczTreeNodeOrder depth = past ++ node :: future := by
      exact (List.take_append_drop k order).symm.trans (congrArg (past ++ ·) hDrop)
    obtain ⟨ρ',hρ',hNext⟩ := P.honestTreeStep_frontier member split tr π R leafKeys hOrder
      (hKeys node) ρ external hρ hExternal
    refine ⟨ρ',by rw [hTake]; exact hρ',?_⟩
    rw [hTake]
    change (order.take (k+1)).foldl (fun ψ n => P.honestTreeStep member split tr π R n ψ) initial = _
    rw [hTake,List.foldl_append]
    change P.honestTreeStep member split tr π R node (P.honestTreePrefix member split tr π R k initial) = _
    rw [hState,hDrop]
    exact hNext

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
