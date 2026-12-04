import Theorems.Lem_QSampVerif_CCZNativeOriginalRawRender
import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeReports
import Theorems.Lem_QSampVerif_ProtocolCCZHonestDecoderReplay
import Theorems.Lem_QSampVerif_ProtocolCCZTypedNodeReplay

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The two inputs of a prepared node come from the original bank and
from the exact live child addresses of its incoming verifier state. -/
noncomputable def originalLiveNodeChildren (node : CCZTreeNode depth) (first : ℕ)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed : NativeCCZKeyState v) : Fin 14 → RegisterKeys v 3 :=
  fun i r => P.liveTreePad digits seed (node.childPacket (cczStateMembers first seed.verifierState) i r)

/-- Replay every literal reply of one original CCZ node in local order. -/
noncomputable def originalLiteralNodeReplay (node : CCZTreeNode depth) (first : ℕ)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (replies : Fin cczDistillationNodeRounds → Str) (seed : NativeCCZKeyState v)
    (stop : Fin (cczDistillationNodeRounds+1)) : Option (NativeCCZKeyState v) :=
  Fin.induction (some seed) (fun k past => past.bind (P.roundAdvance split tracks node first π orders digits k (replies k))) stop

theorem originalLiteralNodeReplay_state (node : CCZTreeNode depth) (first : ℕ)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (replies : Fin cczDistillationNodeRounds → Str) (seed : NativeCCZKeyState v)
    (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (hInitial : state 0 = seed)
    (hStep : ∀ k, P.roundAdvance split tracks node first π orders digits k (replies k) (state k.castSucc) = some (state k.succ)) :
    ∀ j, P.originalLiteralNodeReplay node first digits split tracks π orders replies seed j = some (state j) := by
  intro j
  induction j using Fin.induction with
  | zero => rw [hInitial]; rfl
  | succ k ih =>
    rw [originalLiteralNodeReplay,Fin.induction_succ]
    change (P.originalLiteralNodeReplay node first digits split tracks π orders replies seed k.castSucc).bind
      (P.roundAdvance split tracks node first π orders digits k (replies k)) = _
    rw [ih,Option.bind_some]
    exact hStep k

/-- Strict physical branch on the real pad store and ambient core. The
node's own control bits are resolved from the current raw report. -/
noncomputable def originalStrictNodeAdvance {reports : ℕ} (node : CCZTreeNode depth) (first : ℕ)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (raw : OriginalNodeRecords v) (input : NativeCCZKeyState v × QState ambient) :
    Option (NativeCCZKeyState v × QState ambient) :=
  let aux (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
  let keys := P.originalLiveNodeChildren node first digits input.1
  let order (i : Fin 14) (g : Fin 3) := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
  let fixed := Function.update (cczStateMembers first input.1.verifierState) node
    (originalNodeDerivedMembers split tracks π order aux keys raw.1)
  if OriginalNodeStrictReplayAt split tracks π order aux keys node raw then
    (P.originalLiteralNodeReplay node first digits split tracks π orders
      (fun k => List.ofFn (originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k)) input.1 154).map
      (fun state => (state,P.projectPlacedNode node fixed split tracks raw.1 raw.2.1 raw.2.2 input.2))
  else none

/-- Selecting the current node's members cannot change the key address
of any of its genuine earlier children. -/
theorem originalLiveNodeChildren_update {node : CCZTreeNode depth} (first : ℕ)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed : NativeCCZKeyState v)
    (selected : Fin 14 → Fin 3 → Bool) (i : Fin 14) (r : Fin 3) :
    P.liveTreePad digits seed (node.childPacket (Function.update (cczStateMembers first seed.verifierState) node selected) i r) =
      P.originalLiveNodeChildren node first digits seed i r := by
  unfold originalLiveNodeChildren
  rw [← node.childSource_packet,← node.childSource_packet]
  cases h : node.childSource i with
  | inl l => rfl
  | inr q =>
    have hEarlier := originalChildOrdinal_lt h
    have hNe : q ≠ node := fun he => (Nat.ne_of_lt hEarlier) (congrArg (fun z => (cczTreeNodeOrdinal z).val) he)
    change P.liveTreePad digits seed (Sum.inr (q,CCZNodeAuxPacket.retained
      (Function.update (cczStateMembers first seed.verifierState) node selected q) r)) = _
    rw [Function.update_of_ne hNe]
    rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
