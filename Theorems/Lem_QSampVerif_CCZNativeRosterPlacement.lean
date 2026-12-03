import Theorems.Lem_QSampVerif_CCZNativeRosterRows

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

private theorem fixed_selected (p : CCZNodeAuxPacket) (m : Fin 14 → Fin 3 → Bool) :
    (CCZPacketChoice.fixed p).selected m = p := by
  unfold CCZPacketChoice.fixed CCZPacketChoice.selected
  split <;> rfl

private def liveChoice (i : Fin 14) (r : Fin 3) : CCZPacketChoice :=
  ![⟨(i,1),CCZNodeAuxPacket.upper i 1 false 0,CCZNodeAuxPacket.upper i 1 true 0⟩,
    ⟨(i,2),CCZNodeAuxPacket.upper i 2 false 0,CCZNodeAuxPacket.upper i 2 true 0⟩,
    CCZPacketChoice.fixed (CCZNodeAuxPacket.useH i 3 1)] r

private theorem liveChoice_selected (i : Fin 14) (r : Fin 3) (member : Fin 14 → Fin 3 → Bool) :
    (liveChoice i r).selected member = CCZNodeAuxPacket.useOutput (member i) i r := by
  fin_cases r
  · change (if member i 1 then _ else _) = CCZNodeAuxPacket.upper i 1 (member i 1) 0
    cases member i 1 <;> rfl
  · change (if member i 2 then _ else _) = CCZNodeAuxPacket.upper i 2 (member i 2) 0
    cases member i 2 <;> rfl
  · change (if member 0 0 then _ else _) = CCZNodeAuxPacket.useH i 3 1
    split <;> rfl

/-- The role choices for the literal 78-packet syndrome instruction
word, in exactly its compiler input order. -/
def cczSyndromePacketChoice (w : Fin 78) : CCZPacketChoice :=
  match syndromeSites.symm w with
  | .inl (r,i) => liveChoice i r
  | .inr (.inl (r,c)) => CCZPacketChoice.fixed (CCZNodeAuxPacket.checkX r c)
  | .inr (.inr (r,c)) => CCZPacketChoice.fixed (CCZNodeAuxPacket.checkZ r c)

theorem cczSyndromePacketChoice_placed {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (w : Fin 78) : node.syndromePacket member w = .inr (node,(cczSyndromePacketChoice w).selected (member node)) := by
  change Sum.inr (node, match syndromeSites.symm w with
    | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
    | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
  unfold cczSyndromePacketChoice
  rcases syndromeSites.symm w with ⟨r,i⟩ | (⟨r,c⟩ | ⟨r,c⟩)
  · rw [liveChoice_selected]
  · rw [fixed_selected]
  · rw [fixed_selected]

/-- The inverse-CNOT decoder reads just the data portion of that same
syndrome roster, in the checked 42-packet address order. -/
def cczDecoderPacketChoice (w : Fin 42) : CCZPacketChoice :=
  let p := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm w
  cczSyndromePacketChoice (syndromeDataSite p.1 p.2)

theorem cczDecoderPacketChoice_placed {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (w : Fin 42) : node.decoderInputPacket member w = .inr (node,(cczDecoderPacketChoice w).selected (member node)) := by
  let q := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm w
  exact cczSyndromePacketChoice_placed node member (syndromeDataSite q.1 q.2)

private theorem rosterRows_placed {roles : ℕ} (plan : Fin roles → CCZPacketChoice)
    (q : ∀ {depth : ℕ}, CCZTreeNode depth → CCZPublicMembers depth → Fin roles ↪ CCZTreePacket depth)
    (hq : ∀ {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (r : Fin roles),
      q node member r = .inr (node,(plan r).selected (member node))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {depth width ambient base : ℕ} {roster : List Str}
        (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
        (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
        (∀ p j, R.wire p j = place (.inr (node,p),j)) →
        f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
          packetRows (CCZTreeNode.placePackets (q node member) place) := by
  obtain ⟨f,hf,h⟩ := cczRosterPacketRows_polytime plan
  refine ⟨f,hf,?_⟩
  intro depth width ambient base roster R node member place hPlace
  rw [h R (member node)]
  unfold packetRows
  apply congrArg tup
  apply congrArg List.ofFn
  funext r
  apply congrArg wireList
  apply congrArg List.ofFn
  funext j
  change R.wire ((plan r).selected (member node)) j = place (q node member r,j)
  rw [hPlace,hq]

theorem cczSyndromeRosterRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (node.syndromePacket member) place) :=
  rosterRows_placed cczSyndromePacketChoice CCZTreeNode.syndromePacket cczSyndromePacketChoice_placed

theorem cczDecoderRosterRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (node.decoderInputPacket member) place) :=
  rosterRows_placed cczDecoderPacketChoice CCZTreeNode.decoderInputPacket cczDecoderPacketChoice_placed

def cczEncoderPacketChoice (w : Fin 42) : CCZPacketChoice :=
  let p := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm w
  CCZPacketChoice.fixed (CCZNodeAuxPacket.outer p.1 p.2)

/-- The original 42 placed zero/plus packets before the first outer
CNOT encoder. The encoder does not teleport any physical packet. -/
def cczEncoderPacket {depth : ℕ} (node : CCZTreeNode depth) : Fin 42 ↪ CCZTreePacket depth where
  toFun w := .inr (node,(cczEncoderPacketChoice w).ifFalse)
  inj' := by
    intro a b h
    let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
    have he := congrArg Prod.snd (Sum.inr.inj h)
    change CCZNodeAuxPacket.outer (E.symm a).1 (E.symm a).2 = CCZNodeAuxPacket.outer (E.symm b).1 (E.symm b).2 at he
    exact E.symm.injective (Sum.inl.inj he)

theorem cczEncoderRosterRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (cczEncoderPacket node) place) := by
  apply rosterRows_placed cczEncoderPacketChoice (fun node _ => cczEncoderPacket node)
  intro depth node member w
  rw [show (cczEncoderPacketChoice w).selected (member node) = (cczEncoderPacketChoice w).ifFalse from fixed_selected _ _]
  rfl

def cczDecoderBellPacketChoice (g : Fin 11) (r : Fin 2) : CCZPacketChoice :=
  let a := decoderHadamardWire g
  ![liveChoice a.2 a.1,CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 0)] r

theorem cczDecoderBellPacketChoice_data (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    let a := decoderHadamardWire g
    (cczDecoderBellPacketChoice g 0).selected member = CCZNodeAuxPacket.useOutput (member a.2) a.2 a.1 :=
  liveChoice_selected (decoderHadamardWire g).2 (decoderHadamardWire g).1 member

theorem cczDecoderBellPacketChoice_first (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    (cczDecoderBellPacketChoice g 1).selected member = CCZNodeAuxPacket.decoderH g 0 :=
  fixed_selected _ member

private theorem cczDecoderBellPacket_ne (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    (cczDecoderBellPacketChoice g 0).selected member ≠ (cczDecoderBellPacketChoice g 1).selected member := by
  let a := decoderHadamardWire g
  change (liveChoice a.2 a.1).selected member ≠ (CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 0)).selected member
  rw [liveChoice_selected]
  rw [fixed_selected]
  have h (r : Fin 3) : CCZNodeAuxPacket.useOutput (member a.2) a.2 r ≠ CCZNodeAuxPacket.decoderH g 0 := by
    fin_cases r
    · exact fun e => by cases e
    · exact fun e => by cases e
    · exact CCZNodeAuxPacket.useH_ne_decoderH _ 3 g 1 0
  exact h a.1

/-- The decoder's Bell inputs are the current working data packet and
the first endpoint of its fresh H pair. The second endpoint survives as
the new working packet. The eleven working roles are pairwise distinct. -/
def cczDecoderBellPacket {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (g : Fin 11) : Fin 2 ↪ CCZTreePacket depth where
  toFun r := .inr (node,(cczDecoderBellPacketChoice g r).selected (member node))
  inj' := by
    intro a b h
    have he := congrArg Prod.snd (Sum.inr.inj h)
    fin_cases a <;> fin_cases b
    · rfl
    · exact (cczDecoderBellPacket_ne (member node) g he).elim
    · exact (cczDecoderBellPacket_ne (member node) g he.symm).elim
    · rfl

theorem cczDecoderBellRosterRows_polytime (g : Fin 11) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) place) :=
  rosterRows_placed (cczDecoderBellPacketChoice g) (fun node member => cczDecoderBellPacket node member g)
    (fun _ _ _ => rfl)

end QSampVerif.TriorthogonalCCZ
