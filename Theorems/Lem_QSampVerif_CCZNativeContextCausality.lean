import Theorems.Lem_QSampVerif_CCZNativeContextDispatch
import Theorems.Lem_QSampVerif_ProtocolCCZControlReadPatch

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms

/-- A use's six incoming packet addresses are fixed by already completed child nodes. -/
theorem CCZTreeNode.useInputPacket_agrees {depth : ℕ} (node : CCZTreeNode depth) (m m' : CCZPublicMembers depth)
    (i : Fin 14) (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → m u = m' u) :
    node.useInputPacket m i = node.useInputPacket m' i := by
  have hChild (r : Fin 3) : node.childPacket m i r = node.childPacket m' i r := by
    by_cases h : node.1.val+1 < depth
    · rw [node.childPacket_node m i r h,node.childPacket_node m' i r h]
      unfold CCZTreeNode.retainedPacket
      rw [hEarlier _ (cczTreeChildOrdinal_lt node i h)]
    · have he : node.1.val+1 = depth := by have := node.1.isLt; omega
      rw [node.childPacket_leaf m i r he,node.childPacket_leaf m' i r he]
  apply Function.Embedding.ext
  intro w
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  obtain ⟨r,rfl⟩ := E.surjective w
  change (match E.symm (E r) with
    | .inl a => node.childPacket m i a
    | .inr a => Sum.inr (node,CCZNodeAuxPacket.outer a i)) =
    (match E.symm (E r) with
    | .inl a => node.childPacket m' i a
    | .inr a => Sum.inr (node,CCZNodeAuxPacket.outer a i))
  rw [Equiv.symm_apply_apply]
  cases r with
  | inl a => exact hChild a
  | inr a => rfl

private theorem resolve_agrees {depth : ℕ} (node : CCZTreeNode depth) (m m' : CCZPublicMembers depth)
    (i : Fin 14) (hInputs : node.useInputPacket m i = node.useInputPacket m' i) (r : CCZResolvedUsePacket) :
    node.resolveUseAddress m i r = node.resolveUseAddress m' i r := by
  cases r with
  | inl r => exact DFunLike.congr_fun hInputs r
  | inr r => rfl

/-- The read and write tables, including original key identifiers,
depend only on earlier children and member choices available at this cut. -/
theorem CCZGlobalPreparationLayout.usePacketContext_agrees {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (m m' : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → m u = m' u)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ s.val → m node i g = m' node i g) :
    P.packetContext (node.readRole m split tracks i s) (node.updateRole m tracks i s) =
      P.packetContext (node.readRole m' split tracks i s) (node.updateRole m' tracks i s) := by
  have hInputs := node.useInputPacket_agrees m m' i hEarlier
  have hRead : node.readRole m split tracks i s = node.readRole m' split tracks i s := by
    apply Function.Embedding.ext
    intro r
    change node.resolveUseAddress m i (resolveUsePacket (m node) (cczUseReadRole split tracks i s r)) =
      node.resolveUseAddress m' i (resolveUsePacket (m' node) (cczUseReadRole split tracks i s r))
    rw [cczUseReadRole_agrees split tracks (m node) (m' node) i s hKnown]
    exact resolve_agrees node m m' i hInputs _
  have hWrite : node.updateRole m tracks i s = node.updateRole m' tracks i s := by
    apply Function.Embedding.ext
    intro r
    let q := (cczUseUpdateChoices tracks i s)[r]
    change node.resolveUseAddress m i (resolveUsePacket (m node) q) =
      node.resolveUseAddress m' i (resolveUsePacket (m' node) q)
    have h := cczUseUpdateRole_agrees tracks (m node) (m' node) i s hKnown r
    change resolveUsePacket (m node) q = resolveUsePacket (m' node) q at h
    rw [h]
    exact resolve_agrees node m m' i hInputs _
  rw [hRead,hWrite]

/-- Local round containing the direct outcome that decides the masked
member bit of this controlled invocation. -/
def cczMemberSignalRound (i : Fin 14) (g : Fin 3) : ℕ := 1+10*i.val+(nativeCCZControlReportIndex g).val

private theorem cczMemberSignalRound_before (i : Fin 14) (g : Fin 3) (s : Fin 10)
    (h : (cczUseControlCut g).val ≤ s.val) :
    cczMemberSignalRound i g < 1+(finProdFinEquiv (i,s)).val := by
  have hBefore : (nativeCCZControlReportIndex g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
  change 1+10*i.val+(nativeCCZControlReportIndex g).val < 1+(s.val+10*i.val)
  omega

private def phaseIndex : CCZDistillationRound → ℕ
  | .outerEncoder => 0
  | .use i s => 1+(finProdFinEquiv (i,s)).val
  | .syndrome => 141
  | .outerDecoder => 142
  | .decoderH g => 143+g.val

private theorem phaseIndex_at (k : Fin cczDistillationNodeRounds) : phaseIndex (cczDistillationRoundAt k) = k.val := by
  unfold cczDistillationRoundAt
  split
  · rename_i h
    exact h.symm
  split
  · rename_i h0 h1
    let E : Fin 14 × Fin 10 ≃ Fin 140 := finProdFinEquiv
    let a : Fin 140 := ⟨k.val-1,by omega⟩
    change 1+(E (E.symm a)).val = k.val
    rw [Equiv.apply_symm_apply]
    change 1+(k.val-1) = k.val
    omega
  split
  · rename_i h
    exact h.symm
  split
  · rename_i h
    exact h.symm
  · change 143+(k.val-(1+14*10+1+1)) = k.val
    omega

/-- The native context at a local round is unchanged by later choices.
Only member bits derived from strictly earlier raw direct reports or
earlier nodes can contribute to the wire and key-origin tables. -/
theorem CCZGlobalPreparationLayout.roundPacketContext_agrees {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth)
    (m m' : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → m u = m' u)
    (hLocal : ∀ i g, cczMemberSignalRound i g < k.val → m node i g = m' node i g) :
    P.roundPacketContext split tracks node m k = P.roundPacketContext split tracks node m' k := by
  have hAll (hk : 141 ≤ k.val) : m node = m' node := by
    funext i g
    apply hLocal
    have hi := i.isLt
    have hg := (nativeCCZControlReportIndex g).isLt
    unfold cczMemberSignalRound
    omega
  have hIdx := phaseIndex_at k
  unfold CCZGlobalPreparationLayout.roundPacketContext
  cases hStage : cczDistillationRoundAt k with
  | outerEncoder => rfl
  | use i s =>
    rw [hStage] at hIdx
    change 1+(finProdFinEquiv (i,s)).val = k.val at hIdx
    exact P.usePacketContext_agrees node m m' split tracks i s hEarlier fun g hg =>
      hLocal i g ((cczMemberSignalRound_before i g s hg).trans_eq hIdx)
  | syndrome =>
    rw [hStage] at hIdx
    change 141 = k.val at hIdx
    change P.packetContext _ _ = _
    have hFull := hAll (by omega)
    unfold CCZTreeNode.decoderInputPacket CCZTreeNode.syndromePacket
    simp only [hFull]
  | outerDecoder =>
    rw [hStage] at hIdx
    change 142 = k.val at hIdx
    have hFull := hAll (by omega)
    unfold CCZTreeNode.decoderInputPacket CCZTreeNode.syndromePacket
    simp only [hFull]
  | decoderH g =>
    rw [hStage] at hIdx
    change 143+g.val = k.val at hIdx
    have hFull := hAll (by omega)
    unfold cczDecoderHKeyPacket
    simp only [hFull]

end QSampVerif.TriorthogonalCCZ
