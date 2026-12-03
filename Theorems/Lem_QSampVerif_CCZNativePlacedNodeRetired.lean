import Theorems.Lem_QSampVerif_CCZNativePlacedNodeFresh
import Theorems.Lem_QSampVerif_CCZNativePlacedUseOrder

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem useBankRetired_ne_output (i : Fin 14) (a : UseBankPacket)
    (h : ∀ r, a ≠ useBankOutputSlot node member i r) (j : Fin 14) (r : Fin 3) :
    node.useBankPacket member i a ≠ .inr (node,CCZNodeAuxPacket.useOutput (member node j) j r) := by
  intro he
  have hw : node.useBankPacket member j (useBankOutputSlot node member j r) =
      .inr (node,CCZNodeAuxPacket.useOutput (member node j) j r) := node.useWorkingBank_terminal member j r
  have hh : (i,a) = (j,useBankOutputSlot node member j r) :=
    node.useBankPacket_injective member (he.trans hw.symm)
  have hj : i = j := congrArg Prod.fst hh
  subst j
  exact h r (congrArg Prod.snd hh)

/-- All nonworking original invocation packets are untouched by every
native syndrome and decoder command that follows it. -/
theorem useBankRetired_mem_nodeMemory (i : Fin 14) (a : UseBankPacket)
    (h : ∀ r, a ≠ useBankOutputSlot node member i r) (p : Fin (3*7^v)) :
    let j := P.useBankPlace node member i (useBankPacketIndex a,p)
    j ∉ Set.range (P.syndromePlace node member) ∧ j ∉ Set.range (P.outerDecoderPlace node member) ∧
      ∀ g, j ∉ Set.range (P.decoderBellPlace node member g) := by
  intro j
  have hPlace : j = P.place (node.useBankPacket member i a,p) := P.useBankPlace_packet node member i a p
  rw [hPlace]
  have hSyn : P.place (node.useBankPacket member i a,p) ∉ Set.range (P.syndromePlace node member) := by
    rintro ⟨⟨k,q⟩,he⟩
    have hk := congrArg Prod.fst (P.place.injective he)
    change node.syndromePacket member k = node.useBankPacket member i a at hk
    change Sum.inr (node,match syndromeSites.symm k with
      | .inl (r,l) => CCZNodeAuxPacket.useOutput (member node l) l r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _ at hk
    rcases hSite : syndromeSites.symm k with ⟨r,l⟩ | (⟨r,c⟩ | ⟨r,c⟩) <;> simp only [hSite] at hk
    · exact useBankRetired_ne_output node member i a h l r hk.symm
    · exact useBankPacket_ne_postUseFresh node member i a (.inl (r,c)) hk.symm
    · exact useBankPacket_ne_postUseFresh node member i a (.inr (.inl (r,c))) hk.symm
  refine ⟨hSyn,?_,?_⟩
  · rintro ⟨⟨k,q⟩,he⟩
    change P.place (node.decoderInputPacket member k,q) = _ at he
    obtain ⟨⟨r,l⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective k
    change P.place (node.decoderInputPacket member (transversalAddress l r),q) = _ at he
    rw [node.decoderInputPacket_at member l r] at he
    exact hSyn ⟨(syndromeDataSite r l,q),he⟩
  · intro g
    rintro ⟨⟨k,q⟩,he⟩
    have hk := congrArg Prod.fst (P.place.injective he)
    change Sum.inr (node,(cczDecoderBellPacketChoice g k).selected (member node)) = node.useBankPacket member i a at hk
    fin_cases k
    · change Sum.inr (node,(cczDecoderBellPacketChoice g 0).selected (member node)) = node.useBankPacket member i a at hk
      rw [cczDecoderBellPacketChoice_data] at hk
      exact useBankRetired_ne_output node member i a h _ _ hk.symm
    · change Sum.inr (node,(cczDecoderBellPacketChoice g 1).selected (member node)) = node.useBankPacket member i a at hk
      rw [cczDecoderBellPacketChoice_first] at hk
      exact useBankPacket_ne_postUseFresh node member i a (.inr (.inr (g,0))) hk.symm

/-- Direct access to any retired original packet from the node's preserved
reference, in its exact original whole-bank basis. -/
noncomputable def nodeMemoryRetiredPacket (i : Fin 14) (a : UseBankPacket)
    (h : ∀ r, a ≠ useBankOutputSlot node member i r) (m : P.NativeNodeMemory node member) : Report v :=
  fun p => packetBit (m ⟨P.useBankPlace node member i (useBankPacketIndex a,finProdFinEquiv p),
    P.useBankRetired_mem_nodeMemory node member i a h _⟩)

theorem nodeMemoryRetiredPacket_apply (i : Fin 14) (a : UseBankPacket)
    (h : ∀ r, a ≠ useBankOutputSlot node member i r) (x : Qubits ambient) :
    P.nodeMemoryRetiredPacket node member i a h (P.nodeMemoryWord node member x) =
      (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex a) := by
  funext p
  exact (ambientPacketBasis_used (P.useBankPlace node member i) x (useBankPacketIndex a) p).symm

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
