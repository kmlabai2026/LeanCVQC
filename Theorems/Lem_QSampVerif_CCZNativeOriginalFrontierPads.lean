import Theorems.Lem_QSampVerif_CCZNativeOriginalLayerReplay
import Theorems.Lem_QSampVerif_CCZNativeTreeLiveSources
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralRootScope
import Theorems.Lem_QSampVerif_ProtocolCCZRootBlockDisjoint

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 350000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The explicit terminal pad changes of a strict node preserve any
packet outside the node's honest support. -/
theorem originalNode_liveTreePad_of_outside (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed finish : NativeCCZKeyState v)
    (hAway : ∀ a, (∀ j, cczEncoderPacket node j ≠ a) →
      (∀ i w, a ≠ originalUseBankPacket node member i w) →
      (∀ j, node.decoderInputPacket member j ≠ a) →
      (∀ g, a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1)) → P.liveTreePad digits finish a = P.liveTreePad digits seed a)
    (a : CCZTreePacket depth) (ha : a ∉ node.honestNodePackets member) :
    P.liveTreePad digits finish a = P.liveTreePad digits seed a := by
  apply hAway
  · intro j h
    exact ha (h ▸ node.encoder_mem_honestNodePackets member j)
  · intro i p h
    rw [originalUseBankPacket_eq] at h
    exact ha (h.symm ▸ node.useBank_mem_honestNodePackets member i (targetCCZLocalBank.symm p))
  · intro j h
    exact ha (h ▸ node.decoderInput_mem_honestNodePackets member j)
  · intro g h
    exact ha (h.symm ▸ node.owned_mem_honestNodePackets member (CCZNodeAuxPacket.decoderH g 1))

/-- The remaining original preparations and every unconsumed live
source keep their pads as a strict node advances the tree frontier. -/
theorem originalNode_preserves_frontier (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed finish : NativeCCZKeyState v)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (hOutside : ∀ a, a ∉ node.honestNodePackets member → P.liveTreePad digits finish a = P.liveTreePad digits seed a) :
    (∀ n : CCZTreeNode depth, (cczTreeNodeOrdinal node).val < (cczTreeNodeOrdinal n).val →
      ∀ a : CCZNodeAuxPacket, P.liveTreePad digits finish (.inr (n,a)) = P.liveTreePad digits seed (.inr (n,a))) ∧
    (∀ s ∈ cczLiveSources done, s ∉ node.childSources → ∀ r : Fin 3,
      P.liveTreePad digits finish (s.packet member r) = P.liveTreePad digits seed (s.packet member r)) := by
  refine ⟨?_,?_⟩
  · intro n hLate a
    have hne : node ≠ n := fun h => (Nat.ne_of_lt hLate) (congrArg (fun n => (cczTreeNodeOrdinal n).val) h)
    have hNode := (cczTreeNodeOrdinal node).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
    have hNext := (cczTreeNodeOrdinal n).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
    have hLevels := List.pairwise_iff_getElem.mp (cczTreeNodeOrder_bottomUp depth) _ _ hNode hNext hLate
    rw [cczTreeNodeOrdinal_at node,cczTreeNodeOrdinal_at n] at hLevels
    exact hOutside _ (CCZTreeNode.later_owned_not_mem member hne hLevels a)
  · intro source hLive hUnconsumed r
    have hne : source ≠ Sum.inr node := by
      intro he
      subst source
      have hPast := (mem_cczLiveSources.mp hLive).1
      exact ((List.pairwise_append.mp (hOrder ▸ (cczTreeNodeOrder_pairwise (depth := depth)))).2.2
        node hPast node (by simp)).1 rfl
    exact hOutside _ (CCZTreeNode.magicSource_off_node member hne hUnconsumed r)

/-- Control cells for distinct absolute nodes belong to disjoint ranges. -/
theorem originalNode_controlIndex_ne {old next : ℕ} (h : old ≠ next) (i j : Fin 14) (g h' : Fin 3) :
    NativeCCZVerifierState.controlIndex old i g ≠ NativeCCZVerifierState.controlIndex next j h' := by
  unfold NativeCCZVerifierState.controlIndex
  have hi := ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).isLt
  have hj := ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (j,h')).isLt
  omega

/-- A strict node's control isolation preserves the complete member
choice of any other absolute node, including nodes in other trees. -/
theorem originalNode_otherMembers_eq (seed finish : NativeCCZKeyState v) (abs first : ℕ)
    (hControl : ∀ a, (∀ i g, a ≠ NativeCCZVerifierState.controlIndex abs i g) → finish.controls[a]? = seed.controls[a]?)
    (node : CCZTreeNode depth) (hNe : first+(cczTreeNodeOrdinal node).val ≠ abs) :
    cczStateMembers first finish.verifierState node = cczStateMembers first seed.verifierState node := by
  funext i g
  exact congrArg (fun word : Option Str => (word.getD []).getD 1 false)
    (hControl _ (fun j h => originalNode_controlIndex_ne hNe i j g h))

/-- Along the actual padded node trajectory, every external pad slot
and every other node's control cell retain their starting value. -/
theorem originalNodePath_preserves_outside {nodes : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (node : CCZTreeNode depth) (first : ℕ) (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (raw : Fin cczDistillationNodeRounds → Str) (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (hValid : (state 0).Valid ambient nodes)
    (hAdvance : ∀ k, P.roundAdvance split tracks node first π orders digits k (raw k) (state k.castSucc) = some (state k.succ))
    (j : Fin (cczDistillationNodeRounds+1)) :
    (state j).Valid ambient nodes ∧
    (∀ w : Fin ambient, w ∉ Set.range P.place → (state j).pads[w.val]? = (state 0).pads[w.val]?) ∧
    (∀ a, (∀ i g, a ≠ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g) →
      (state j).controls[a]? = (state 0).controls[a]?) := by
  induction j using Fin.induction with
  | zero => exact ⟨hValid,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih =>
    have hNext : (state k.succ).Valid ambient nodes :=
      P.roundAdvance_valid split tracks node first π orders digits k (raw k) ih.1 (by rw [hAdvance k]; simp)
    obtain ⟨hOutside,hOutsideControls⟩ := P.roundAdvance_preserves_otherRoots split tracks node first π orders digits k (raw k)
      (state k.castSucc) (state k.succ) ih.1.1 (hAdvance k)
    exact ⟨hNext,fun w hw => (hOutside w hw).trans (ih.2.1 w hw),
      fun a ha => (hOutsideControls a (fun i g => (ha i g).symm)).trans (ih.2.2 a ha)⟩

/-- External physical pad-slot preservation protects the typed live
pad of every packet on a disjoint accepted CCZ chart. -/
theorem originalNode_otherRoot_liveTreePad {before' after' : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout v depth ambient before' after') (hDisjoint : Disjoint (Set.range P.place) (Set.range Q.place))
    (digits : ∀ w ∈ Q.keys, w.length ≤ 2) (seed finish : NativeCCZKeyState v)
    (hOutside : ∀ w : Fin ambient, w ∉ Set.range P.place → finish.pads[w.val]? = seed.pads[w.val]?)
    (a : CCZTreePacket depth) : Q.liveTreePad digits finish a = Q.liveTreePad digits seed a := by
  let p : Fin (3*7^v) := ⟨0,by positivity⟩
  have hNot : Q.place (a,p) ∉ Set.range P.place := fun h => Set.disjoint_left.mp hDisjoint h ⟨(a,p),rfl⟩
  unfold liveTreePad
  rw [hOutside _ hNot]

/-- Before Section 10 writes the pad table, each live lookup uses the
packet's original authenticated preparation key. -/
theorem originalTree_initialLivePad (digits : ∀ w ∈ P.keys, w.length ≤ 2) (nodes : ℕ) (a : CCZTreePacket depth) :
    P.liveTreePad digits (NativeCCZKeyState.initial ambient nodes) a = P.originalPacketPad a digits := by
  unfold liveTreePad NativeCCZKeyState.initial
  simp only [List.getElem?_replicate,Fin.isLt,if_pos,Option.getD_some,Option.getD_none]

/-- The original controller starts with every in-range private control
cell empty and fills it only at the corresponding native node. -/
theorem originalNode_initialControl (wires nodes abs : ℕ) (hAbs : abs < nodes) (i : Fin 14) (g : Fin 3) :
    (NativeCCZKeyState.initial (v := v) wires nodes).controls[NativeCCZVerifierState.controlIndex abs i g]? = some [] := by
  simp only [NativeCCZKeyState.initial,List.getElem?_replicate,if_pos (NativeCCZVerifierState.controlIndex_lt hAbs i g)]

/-- Each child of the next node has the pad of its current unconsumed
source in the original bottom-up frontier. -/
theorem originalNode_childPads_of_frontier (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed : NativeCCZKeyState v) (keys : MagicSource depth → RegisterKeys v 3)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (hLive : ∀ s ∈ cczLiveSources done, ∀ r : Fin 3, P.liveTreePad digits seed (s.packet member r) = keys s r)
    (i : Fin 14) (r : Fin 3) : P.liveTreePad digits seed (node.childPacket member i r) = keys (node.childSource i) r := by
  rw [← node.childSource_packet member i r]
  exact hLive _ (cczLiveSources_contains_children hOrder (CCZTreeNode.mem_childSources.mpr ⟨i,rfl⟩)) r

/-- The next live pad table contains the retained output and every
unconsumed former input, all at their original physical addresses. -/
theorem originalNode_updates_live_frontier (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed finish : NativeCCZKeyState v) (keys : MagicSource depth → RegisterKeys v 3)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (hLive : ∀ s ∈ cczLiveSources done, ∀ r : Fin 3, P.liveTreePad digits seed (s.packet member r) = keys s r)
    (hKept : ∀ r : Fin 3, P.liveTreePad digits finish (node.retainedPacket member r) = keys (.inr node) r)
    (hOutside : ∀ a, a ∉ node.honestNodePackets member → P.liveTreePad digits finish a = P.liveTreePad digits seed a) :
    ∀ s ∈ cczLiveSources (done ++ [node]), ∀ r : Fin 3, P.liveTreePad digits finish (s.packet member r) = keys s r := by
  intro s hs r
  rw [cczLiveSources_next hOrder,Finset.mem_insert,Finset.mem_sdiff] at hs
  rcases hs with rfl | ⟨hEarlier,hUnconsumed⟩
  · exact hKept r
  · exact ((P.originalNode_preserves_frontier node member digits seed finish hOrder hOutside).2 s hEarlier hUnconsumed r).trans
      (hLive s hEarlier r)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
