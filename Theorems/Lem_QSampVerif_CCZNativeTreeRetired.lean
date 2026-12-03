import Theorems.Lem_QSampVerif_CCZNativeTreeWires
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeSupport

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

theorem terminalOutside_mem_retired (j : OutsideSelection firstCandidateAddress) :
    node.decoderWorkingPackets member 11 j ∈ node.retiredNodePackets member := by
  refine ⟨node.owned_mem_honestNodePackets member _,?_⟩
  rintro ⟨r,hr⟩
  rw [← node.decoderWorkingPackets_terminal member r] at hr
  exact j.2 ⟨r,(node.decoderWorkingPackets member 11).injective hr⟩

private theorem decoderBellData_ne_retainedOtherTag (g : Fin 11) (r : Fin 2) :
    decoderHadamardWire g ≠ (r.castSucc,0) := by decide +revert

private theorem useOutput_ne_decoderReceiver (i : Fin 14) (r : Fin 3) :
    CCZNodeAuxPacket.useOutput (member node i) i r ≠ CCZNodeAuxPacket.decoderH 9 1 := by
  intro e
  apply useBankPacket_ne_postUseFresh node member i (useBankOutputSlot node member i r)
    (.inr (.inr (9,1)))
  rw [show node.useBankPacket member i (useBankOutputSlot node member i r) =
      .inr (node,CCZNodeAuxPacket.useOutput (member node i) i r)
      from node.useWorkingBank_terminal member i r,e]
  rfl

theorem bell_mem_retired (g : Fin 11) (j : Fin 2) :
    cczDecoderBellPacket node member g j ∈ node.retiredNodePackets member := by
  refine ⟨node.decoderBell_mem_honestNodePackets member g j,?_⟩
  rintro ⟨r,hr⟩
  have h := congrArg Prod.snd (Sum.inr.inj hr)
  change CCZNodeAuxPacket.retained (member node) r = (cczDecoderBellPacketChoice g j).selected (member node) at h
  fin_cases j
  · change _ = (cczDecoderBellPacketChoice g 0).selected (member node) at h
    rw [cczDecoderBellPacketChoice_data] at h
    let t := decoderHadamardWire g
    change CCZNodeAuxPacket.retained (member node) r = CCZNodeAuxPacket.useOutput (member node t.2) t.2 t.1 at h
    fin_cases r
    · have he := @CCZNodeAuxPacket.useOutput_injective (member node) (0,0) t
        (show CCZNodeAuxPacket.useOutput (member node 0) 0 0 = _ from h)
      exact decoderBellData_ne_retainedOtherTag g 0 he.symm
    · have he := @CCZNodeAuxPacket.useOutput_injective (member node) (1,0) t
        (show CCZNodeAuxPacket.useOutput (member node 0) 0 1 = _ from h)
      exact decoderBellData_ne_retainedOtherTag g 1 he.symm
    · exact node.useOutput_ne_decoderReceiver member t.2 t.1 h.symm
  · change _ = (cczDecoderBellPacketChoice g 1).selected (member node) at h
    rw [cczDecoderBellPacketChoice_first] at h
    fin_cases r
    · cases h
    · cases h
    · have e : (1 : Fin 2) = 0 := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
      exact (by decide : (1 : Fin 2) ≠ 0) e

theorem checkX_mem_retired (i j : Fin 3) :
    Sum.inr (node,CCZNodeAuxPacket.checkX i j) ∈ node.retiredNodePackets member := by
  refine ⟨node.owned_mem_honestNodePackets member _,?_⟩
  rintro ⟨r,hr⟩
  have h : CCZNodeAuxPacket.retained (member node) r = CCZNodeAuxPacket.checkX i j :=
    congrArg Prod.snd (Sum.inr.inj hr)
  fin_cases r <;> cases h

theorem checkZ_mem_retired (i : Fin 3) (j : Fin 9) :
    Sum.inr (node,CCZNodeAuxPacket.checkZ i j) ∈ node.retiredNodePackets member := by
  refine ⟨node.owned_mem_honestNodePackets member _,?_⟩
  rintro ⟨r,hr⟩
  have h : CCZNodeAuxPacket.retained (member node) r = CCZNodeAuxPacket.checkZ i j :=
    congrArg Prod.snd (Sum.inr.inj hr)
  fin_cases r <;> cases h

theorem unusedUseBank_mem_retired (i : Fin 14) (a : UseBankPacket)
    (ha : ∀ r, a ≠ useBankOutputSlot node member i r) :
    node.useBankPacket member i a ∈ node.retiredNodePackets member := by
  refine ⟨node.useBank_mem_honestNodePackets member i a,?_⟩
  rintro ⟨r,hr⟩
  have he (s : Fin 3) (hs : node.retainedPacket member r = .inr (node,CCZNodeAuxPacket.useOutput (member node 0) 0 s)) :
      False := by
    have hw := node.useWorkingBank_terminal member 0 s
    change node.useBankPacket member 0 (useBankOutputSlot node member 0 s) = _ at hw
    have hij : (i,a) = (0,useBankOutputSlot node member 0 s) :=
      node.useBankPacket_injective member (hr.symm.trans (hs.trans hw.symm))
    have ei : i = (0 : Fin 14) := congrArg Prod.fst hij
    subst i
    exact ha s (congrArg Prod.snd hij)
  fin_cases r
  · exact he 0 rfl
  · exact he 1 rfl
  · exact useBankPacket_ne_postUseFresh node member i a (.inr (.inr (9,1))) hr.symm

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

def RetiredAgree (x y : Qubits ambient) : Prop :=
  ∀ (a : CCZTreePacket depth) (p : Fin (3*7^v)), a ∈ node.retiredNodePackets member →
    x (P.place (a,p)) = y (P.place (a,p))

theorem decoderReport_retired_congr {x y : Qubits ambient} (h : P.RetiredAgree node member x y)
    {a : CCZTreePacket depth} (ha : a ∈ node.retiredNodePackets member) :
    P.decoderPacketReport x a = P.decoderPacketReport y a := by
  funext p
  exact congrArg packetBit (h a (finProdFinEquiv p) ha)

theorem decoderTail_retired_congr {x y : Qubits ambient} (h : P.RetiredAgree node member x y) :
    (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2 =
      (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 y)).2 := by
  funext j
  exact P.decoderReport_retired_congr node member h (node.terminalOutside_mem_retired member j)

theorem decoderBell_retired_congr {x y : Qubits ambient} (h : P.RetiredAgree node member x y) (g : Fin 11) :
    P.decoderBasisBellReport node member g x = P.decoderBasisBellReport node member g y := by
  let q := P.decoderBellPlace node member g
  have he (r : Fin 2) : (ambientPacketBasis q x).1 r = (ambientPacketBasis q y).1 r := by
    funext p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    exact congrArg packetBit (h _ _ (node.bell_mem_retired member g r))
  exact Prod.ext (he 0) (he 1)

theorem syndrome_retired_congr {x y : Qubits ambient} (h : P.RetiredAgree node member x y) :
    P.syndromeBasisReport node member x = P.syndromeBasisReport node member y := by
  rw [P.syndromeBasisReport_eq,P.syndromeBasisReport_eq]
  let q := P.syndromePlace node member
  have he (r : Fin 78) (hr : node.syndromePacket member r ∈ node.retiredNodePackets member) :
      (ambientPacketBasis q x).1 r = (ambientPacketBasis q y).1 r := by
    funext p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    exact congrArg packetBit (h _ _ hr)
  apply Prod.ext
  · funext i j
    apply he
    change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inr (i,j)))) with
      | .inl (r,k) => CCZNodeAuxPacket.useOutput (member node k) k r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) ∈ _
    rw [Equiv.symm_apply_apply]
    exact node.checkZ_mem_retired member i j
  · funext i j
    apply he
    change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inl (i,j)))) with
      | .inl (r,k) => CCZNodeAuxPacket.useOutput (member node k) k r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) ∈ _
    rw [Equiv.symm_apply_apply]
    exact node.checkX_mem_retired member i j

theorem memoryBankBasis_retired_congr {x y : Qubits ambient} (h : P.RetiredAgree node member x y) (i : Fin 14) :
    P.nodeMemoryBankBasis node member i (P.nodeMemoryWord node member x) =
      P.nodeMemoryBankBasis node member i (P.nodeMemoryWord node member y) := by
  funext b
  obtain ⟨a,rfl⟩ := useBankPacketIndex.surjective b
  by_cases ha : ∀ r, a ≠ useBankOutputSlot node member i r
  · rw [P.nodeMemoryBankBasis_retired node member i a ha,P.nodeMemoryBankBasis_retired node member i a ha]
    funext p
    rw [ambientPacketBasis_used,ambientPacketBasis_used,P.useBankPlace_packet]
    exact congrArg packetBit (h _ _ (node.unusedUseBank_mem_retired member i a ha))
  · simp only [nodeMemoryBankBasis,Equiv.symm_apply_apply,dif_neg ha]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
