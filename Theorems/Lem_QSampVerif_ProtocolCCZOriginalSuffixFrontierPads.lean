import Theorems.Lem_QSampVerif_ProtocolCCZOriginalLiveRound
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierPads

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection
open scoped Classical

noncomputable section

private theorem futureChild_live {depth : ℕ} (done : List (CCZTreeNode depth)) (node : CCZTreeNode depth)
    (hNode : node ∉ done) (i : Fin 14) :
    (match node.childSource i with | .inl _ => True | .inr p => p ∈ done) → node.childSource i ∈ cczLiveSources done := by
  intro hCreated
  refine mem_cczLiveSources.mpr ⟨hCreated,?_⟩
  intro n hn hConsumed
  obtain ⟨j,hChild⟩ := CCZTreeNode.mem_childSources.mp hConsumed
  exact hNode ((CCZTreeNode.childSource_unique hChild).1 ▸ hn)

private theorem liveSource_packet_of_members {depth : ℕ} (done : List (CCZTreeNode depth))
    (old next : CCZPublicMembers depth) (h : ∀ n ∈ done, next n = old n)
    (p : MagicSource depth) (hp : p ∈ cczLiveSources done) (r : Fin 3) : p.packet next r = p.packet old r := by
  cases p with
  | inl leaf => rfl
  | inr node =>
    have hNode : node ∈ done := (mem_cczLiveSources.mp hp).1
    exact congrArg (fun g => (Sum.inr (node,CCZNodeAuxPacket.retained g r) : CCZTreePacket depth)) (h node hNode)

/-- The packets any later node can access consist of its future supplies, future child supplies,
and the exact still-live outputs of completed nodes. Earlier discarded nodes provide no additional slots. -/
theorem liveTreePad_agree_of_frontier {v depth ambient : ℕ} {before after before' after' : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient before' after')
    (digitsP : ∀ k ∈ P.keys,k.length ≤ 2) (digitsQ : ∀ k ∈ Q.keys,k.length ≤ 2)
    (s t : NativeCCZKeyState v) (done : List (CCZTreeNode depth)) (old next : CCZPublicMembers depth)
    (hMember : ∀ n ∈ done, next n = old n)
    (hLive : ∀ p ∈ cczLiveSources done, ∀ r, P.liveTreePad digitsP s (p.packet old r) = Q.liveTreePad digitsQ t (p.packet old r))
    (hFresh : ∀ n ∉ done, ∀ a : CCZNodeAuxPacket, P.liveTreePad digitsP s (.inr (n,a)) = Q.liveTreePad digitsQ t (.inr (n,a)))
    (node : CCZTreeNode depth) (hNode : node ∉ done) (p : CCZTreePacket depth) (hp : p ∈ node.honestNodePackets next) :
    P.liveTreePad digitsP s p = Q.liveTreePad digitsQ t p := by
  rcases hp with ⟨a,rfl⟩ | ⟨⟨i,r⟩,rfl⟩
  · exact hFresh node hNode a
  · change P.liveTreePad digitsP s (node.childPacket next i r) = Q.liveTreePad digitsQ t (node.childPacket next i r)
    rw [← node.childSource_packet next i r]
    cases he : node.childSource i with
    | inl leaf =>
      have hp := futureChild_live done node hNode i (by rw [he]; trivial)
      rw [he] at hp
      rw [liveSource_packet_of_members done old next hMember _ hp]
      exact hLive _ hp r
    | inr child =>
      by_cases hd : child ∈ done
      · have hp := futureChild_live done node hNode i (by rwa [he])
        rw [he] at hp
        rw [liveSource_packet_of_members done old next hMember _ hp]
        exact hLive _ hp r
      · exact hFresh child hd _

end
end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
