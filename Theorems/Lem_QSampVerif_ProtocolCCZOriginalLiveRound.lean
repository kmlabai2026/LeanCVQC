import Theorems.Lem_QSampVerif_ProtocolCCZEffectivePadAgreement
import Theorems.Lem_QSampVerif_ProtocolCCZRetainedKeyReplay
import Theorems.Lem_QSampVerif_CCZNativeTreeWires

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10300
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection
open scoped Classical

noncomputable section

namespace CCZEffectivePadAgreement

variable {v : ℕ} {slots : Set ℕ} {l r : ℕ → Pad (Positions v)} {s t : NativeCCZKeyState v}

theorem members (h : CCZEffectivePadAgreement slots l r s t) (depth first : ℕ) :
    cczStateMembers (depth := depth) first s.verifierState = cczStateMembers first t.verifierState := by
  unfold cczStateMembers NativeCCZVerifierState.member
  change (fun node i g => (s.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]?.getD []).getD 1 false) = _
  rw [h.controls]
  rfl

theorem privateControl (h : CCZEffectivePadAgreement slots l r s t) (node : ℕ) (i : Fin 14) (g : Fin 3) :
    s.verifierState.privateControl node i g = t.verifierState.privateControl node i g :=
  congrArg (fun cs : List Str => (cs[NativeCCZVerifierState.controlIndex node i g]?.getD []).getD 0 false) h.controls

end CCZEffectivePadAgreement

private theorem resolveUseAddress_live {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (q : CCZResolvedUsePacket) : node.resolveUseAddress member i q ∈ node.honestNodePackets member := by
  cases q with
  | inl r => exact node.useBank_mem_honestNodePackets member i (.inl r)
  | inr p => exact node.owned_mem_honestNodePackets member p

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P Q : CCZGlobalPreparationLayout v depth ambient before after)

/-- A packet's original physical pad is stored at the anchor of its authenticated block. -/
def packetPadSlot (a : CCZTreePacket depth) : ℕ := (P.place (a,⟨0,by positivity⟩)).val

theorem packetPadSlot_injective : Function.Injective P.packetPadSlot := by
  intro a b h
  exact congrArg Prod.fst (P.place.injective (Fin.ext h))

theorem packetPadSlot_eq_of_place (hPlace : P.place = Q.place) (a : CCZTreePacket depth) : P.packetPadSlot a = Q.packetPadSlot a :=
  congrArg (fun e : CCZTreePacket depth × Fin (3*7^v) ↪ Fin ambient => (e (a,⟨0,by positivity⟩)).val) hPlace

/-- An original node reads only the private order bits at its own fourteen ordered gadget banks. -/
theorem roundAdvance_eq_of_controlOrders
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (l r : List Bool)
    (digits : ∀ d ∈ P.keys,d.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v)
    (h : ∀ i g, l.getD (cczUseControlJob (firstNodeJob before node) i g) false =
      r.getD (cczUseControlJob (firstNodeJob before node) i g) false) :
    P.roundAdvance split tracks node first π l digits k raw s =
      P.roundAdvance split tracks node first π r digits k raw s := by
  unfold roundAdvance
  cases eq : cczDistillationRoundAt k with
  | use i stage => simp only [h i (cczUseControlGroup stage)]
  | outerEncoder | syndrome | outerDecoder | decoderH => rfl

/-- An actual original node round sees only the effective live incoming, fresh auxiliary and decoder keys.
Its output preserves agreement on the future pad slots even when consumed keys or fallback records differ. -/
theorem roundAdvance_effectiveAgreement {slots : Set ℕ} {fallbackL fallbackR : ℕ → Pad (Positions v)}
    (hPlace : P.place = Q.place) (hP : ∀ d ∈ P.keys,d.length ≤ 2) (hQ : ∀ d ∈ Q.keys,d.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (k : Fin cczDistillationNodeRounds) (raw : Str) (s t : NativeCCZKeyState v)
    (h : CCZEffectivePadAgreement slots fallbackL fallbackR s t) :
    let member := cczStateMembers first s.verifierState
    (∀ a ∈ node.honestNodePackets member, P.packetPadSlot a ∈ slots) →
    (∀ a ∈ node.honestNodePackets member, P.originalPacketPad a hP = fallbackL (P.packetPadSlot a)) →
    (∀ a ∈ node.honestNodePackets member, Q.originalPacketPad a hQ = fallbackR (P.packetPadSlot a)) →
    Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
      (P.roundAdvance split tracks node first π orders hP k raw s) (Q.roundAdvance split tracks node first π orders hQ k raw t) := by
  intro member hSlots hl hr
  have hMember : cczStateMembers first t.verifierState = member := (h.members depth first).symm
  let A {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :=
    P.typedPacketContext r w hP
  let B {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :=
    Q.typedPacketContext r w hQ
  let ok {n : ℕ} (r : Fin n ↪ CCZTreePacket depth) := ∀ i, r i ∈ node.honestNodePackets member
  have hRead {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :
      (A r w).read = (B r w).read := congrArg (CCZTreeNode.placePackets r) hPlace
  have hWrite {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :
      (A r w).write = (B r w).write := congrArg (CCZTreeNode.placePackets w) hPlace
  have hKeyRead {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth)
      (hR : ok r) : (A r w).readKeys s = (B r w).readKeys t := by
    funext i
    rw [P.typedPacketContext_readKeys_at,Q.typedPacketContext_readKeys_at]
    unfold liveTreePad
    have hSlot : P.packetPadSlot (r i) = Q.packetPadSlot (r i) := P.packetPadSlot_eq_of_place Q hPlace _
    change (s.pads[P.packetPadSlot (r i)]?.getD none).getD (P.originalPacketPad (r i) hP) =
      (t.pads[Q.packetPadSlot (r i)]?.getD none).getD (Q.originalPacketPad (r i) hQ)
    rw [hl _ (hR i),hr _ (hR i),← hSlot]
    exact h.live _ (hSlots _ (hR i))
  have hStatic {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth)
      (hR : ok r) (patch : RegisterKeys v reads → Option (RegisterKeys v writes)) :
      Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
        ((A r w).applyPatch s (patch ((A r w).readKeys s)))
        ((B r w).applyPatch t (patch ((B r w).readKeys t))) := by
    rw [← hKeyRead r w hR]
    exact h.applyPatch (A r w) (B r w) (hWrite r w) _
  unfold roundAdvance
  dsimp only
  rw [hMember]
  cases hn : cczDistillationRoundAt k with
  | outerEncoder =>
    exact hStatic (cczEncoderPacket node) (cczEncoderPacket node) (node.encoder_mem_honestNodePackets member)
      (fun p => some (runThreeBlockCnotKeys outerEncoderGates p))
  | use i stage =>
    let r := node.readRole member split tracks i stage
    let w := (finCongr (cczUseWriteRoleCount_eq tracks i stage).symm).toEmbedding.trans (node.updateRole member tracks i stage)
    let g := cczUseControlGroup stage
    let abs := first+(cczTreeNodeOrdinal node).val
    let cell := NativeCCZVerifierState.controlIndex abs i g
    let bit := s.verifierState.privateControl abs i g
    let order := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    have hR : ok r := fun j => resolveUseAddress_live node member i _
    have hW : ok w := fun j => resolveUseAddress_live node member i _
    have hb : t.verifierState.privateControl abs i g = bit := (h.privateControl abs i g).symm
    change Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
      (nativeCCZUseAdvance split tracks π s raw bit order cell stage (A r w))
      (nativeCCZUseAdvance split tracks π t raw (t.verifierState.privateControl abs i g) order cell stage (B r w))
    rw [hb]
    apply nativeCCZUseAdvance_effectiveAgreement split tracks π stage (A r w) (B r w) s t raw bit order cell h (hRead r w) (hWrite r w)
    · exact fun j => hSlots _ (hR j)
    · exact fun j => hSlots _ (hW j)
    · exact fun j => hl _ (hR j)
    · intro j
      change Q.originalPacketPad (r j) hQ = fallbackR (Q.packetPadSlot (r j))
      rw [← P.packetPadSlot_eq_of_place Q hPlace]
      exact hr _ (hR j)
    · exact fun j => hl _ (hW j)
    · intro j
      change Q.originalPacketPad (w j) hQ = fallbackR (Q.packetPadSlot (w j))
      rw [← P.packetPadSlot_eq_of_place Q hPlace]
      exact hr _ (hW j)
  | syndrome =>
    exact hStatic (node.syndromePacket member) (node.decoderInputPacket member) (node.syndrome_mem_honestNodePackets member)
      (fun p => nativeCCZAuthenticatedSyndromeKeys π p raw)
  | outerDecoder =>
    exact hStatic (node.decoderInputPacket member) (node.decoderInputPacket member) (node.decoderInput_mem_honestNodePackets member)
      (fun p => some (runThreeBlockCnotKeys outerDecoderGates p))
  | decoderH j =>
    exact hStatic (cczDecoderHKeyPacket node member j) (cczDecoderHRecipient node j)
      (fun z => node.owned_mem_honestNodePackets member _) (fun p => nativeCCZAuthenticatedHKeys π p 0 1 (p 2) raw)

end CCZGlobalPreparationLayout
end
end QSampVerif.TriorthogonalCCZ
