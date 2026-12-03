import Theorems.Lem_QSampVerif_CCZNativeTreeFrontier

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

theorem owned_mem_honestNodePackets (a : CCZNodeAuxPacket) :
    Sum.inr (node,a) ∈ node.honestNodePackets member := Or.inl ⟨a,rfl⟩

theorem child_mem_honestNodePackets (i : Fin 14) (r : Fin 3) :
    node.childPacket member i r ∈ node.honestNodePackets member := Or.inr ⟨(i,r),rfl⟩

theorem useBank_mem_honestNodePackets (i : Fin 14) (a : UseBankPacket) :
    node.useBankPacket member i a ∈ node.honestNodePackets member := by
  rcases a with r | r
  · let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    change (match e.symm r with
      | .inl t => node.childPacket member i t
      | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t i)) ∈ _
    rcases e.symm r with t | t
    · exact node.child_mem_honestNodePackets member i t
    · exact node.owned_mem_honestNodePackets member _
  · exact node.owned_mem_honestNodePackets member _

theorem syndrome_mem_honestNodePackets (r : Fin 78) :
    node.syndromePacket member r ∈ node.honestNodePackets member :=
  node.owned_mem_honestNodePackets member _

theorem decoderInput_mem_honestNodePackets (r : Fin 42) :
    node.decoderInputPacket member r ∈ node.honestNodePackets member :=
  node.syndrome_mem_honestNodePackets member _

theorem decoderBell_mem_honestNodePackets (g : Fin 11) (r : Fin 2) :
    cczDecoderBellPacket node member g r ∈ node.honestNodePackets member :=
  node.owned_mem_honestNodePackets member _

theorem encoder_mem_honestNodePackets (r : Fin 42) :
    cczEncoderPacket node r ∈ node.honestNodePackets member :=
  node.owned_mem_honestNodePackets member _

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Physical support of the full independently supplied node, including
every decoder recipient and both values of each private member choice. -/
def honestNodeWires : Set (Fin ambient) :=
  {j | ∃ (a : CCZTreePacket depth) (p : Fin (3*7^v)), a ∈ node.honestNodePackets member ∧ P.place (a,p) = j}

theorem roleWires_subset_honestNodeWires {n : ℕ} (q : Fin n ↪ CCZTreePacket depth)
    (h : ∀ r, q r ∈ node.honestNodePackets member) :
    Set.range (CCZTreeNode.placePackets q P.place) ⊆ P.honestNodeWires node member := by
  rintro j ⟨⟨r,p⟩,he⟩
  exact ⟨q r,p,h r,he⟩

theorem useBankWires_subset_honestNodeWires (i : Fin 14) :
    Set.range (P.useBankPlace node member i) ⊆ P.honestNodeWires node member := by
  rintro j ⟨⟨r,p⟩,he⟩
  let a := useBankPacketIndex.symm r
  exact ⟨node.useBankPacket member i a,p,node.useBank_mem_honestNodePackets member i a,he⟩

/-- Independent ambient inputs outside the full original preparation
support of the node. The restriction includes no fresh decoder receiver. -/
abbrev HonestOutsideNode :=
  {j : Fin ambient // j ∉ P.honestNodeWires node member} → Bool

def outsideNodeWord (x : Qubits ambient) : P.HonestOutsideNode node member := fun j => x j

def nodeSpectatorOutside (r : P.NativeNodeSpectator node member) : P.HonestOutsideNode node member := fun j =>
  let hS := P.roleWires_subset_honestNodeWires node member (node.syndromePacket member)
    (node.syndrome_mem_honestNodePackets member)
  let hD := P.roleWires_subset_honestNodeWires node member (node.decoderInputPacket member)
    (node.decoderInput_mem_honestNodePackets member)
  let hB := fun g => P.roleWires_subset_honestNodeWires node member (cczDecoderBellPacket node member g)
    (node.decoderBell_mem_honestNodePackets member g)
  let hE := P.roleWires_subset_honestNodeWires node member (cczEncoderPacket node)
    (node.encoder_mem_honestNodePackets member)
  r ⟨⟨j.1,fun hs => j.2 (hS hs),fun hd => j.2 (hD hd),fun g hb => j.2 (hB g hb)⟩,
    fun he => j.2 (hE he),fun i hu => j.2 (P.useBankWires_subset_honestNodeWires node member i hu)⟩

theorem nodeSpectatorOutside_word (x : Qubits ambient) :
    P.nodeSpectatorOutside node member (P.nodeMemorySpectators node member (P.nodeMemoryWord node member x)) =
      P.outsideNodeWord node member x := rfl

/-- The original physical addresses make every retired record from an
earlier step a coordinate of this step's independent complement. -/
theorem place_retired_outside_later {a b : CCZTreeNode depth}
    (h : Disjoint (a.retiredNodePackets member) (b.honestNodePackets member)) {r : CCZTreePacket depth}
    (hr : r ∈ a.retiredNodePackets member) (q : Fin (3*7^v)) :
    P.place (r,q) ∉ P.honestNodeWires b member := by
  rintro ⟨s,p,hs,he⟩
  have ep := congrArg Prod.fst (P.place.injective he)
  change s = r at ep
  subst s
  exact Set.disjoint_left.mp h hr hs

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
