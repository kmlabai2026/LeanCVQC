import Theorems.Lem_QSampVerif_CCZNativeRosterPlacement

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

private def retainedChoice (r : Fin 3) : CCZPacketChoice :=
  ![⟨(0,1),CCZNodeAuxPacket.upper 0 1 false 0,CCZNodeAuxPacket.upper 0 1 true 0⟩,
    ⟨(0,2),CCZNodeAuxPacket.upper 0 2 false 0,CCZNodeAuxPacket.upper 0 2 true 0⟩,
    CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH 9 1)] r

private theorem retainedChoice_selected (r : Fin 3) (member : Fin 14 → Fin 3 → Bool) :
    (retainedChoice r).selected member = CCZNodeAuxPacket.retained member r := by
  fin_cases r
  · change (if member 0 1 then _ else _) = CCZNodeAuxPacket.upper 0 1 (member 0 1) 0
    cases member 0 1 <;> rfl
  · change (if member 0 2 then _ else _) = CCZNodeAuxPacket.upper 0 2 (member 0 2) 0
    cases member 0 2 <;> rfl
  · change (if member 0 0 then _ else _) = CCZNodeAuxPacket.decoderH 9 1
    split <;> rfl

/-- The exact physical three-packet output of an accepted node, also
used as its original input address by whichever parent consumes it. -/
def cczRetainedPacket {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Fin 3 ↪ CCZTreePacket depth :=
  ⟨node.retainedPacket member,fun _ _ h => CCZNodeAuxPacket.retained_injective _ (congrArg Prod.snd (Sum.inr.inj h))⟩

theorem cczRetainedRosterRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
      (∀ p j, R.wire p j = place (.inr (node,p),j)) →
      f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
        packetRows (CCZTreeNode.placePackets (cczRetainedPacket node member) place) := by
  obtain ⟨f,hf,h⟩ := cczRosterPacketRows_polytime retainedChoice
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
  change R.wire ((retainedChoice r).selected (member node)) j = place (node.retainedPacket member r,j)
  rw [retainedChoice_selected,hPlace]
  rfl

/-- The received selector record at each of the 42 public controlled
calls is simply serialized in injection order, without reinterpreting
the verifier's hidden control bit. -/
theorem cczPublicMemberWord_fromBits_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ member : Fin 14 → Fin 3 → Bool,
      f (List.ofFn fun j : Fin 42 =>
        let p := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm j
        member p.1 p.2) = cczPublicMemberWord member := by
  let f := StringTransducers.rewriteBits [] [] (fun b => selfDelim (unary b.toNat))
  refine ⟨f,StringTransducers.rewriteBits_polytime ..,?_⟩
  intro member
  simp only [f,StringTransducers.rewriteBits,List.nil_append,List.append_nil,cczPublicMemberWord,tup,List.ofFn_eq_map]
  simp only [List.flatMap_map]

end QSampVerif.TriorthogonalCCZ
