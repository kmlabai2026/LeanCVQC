import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeUseTerminal
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeRetired

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev UseOutside := AmbientPacketReference (P.fullBankPlace node member)
private abbrev SynOutside := AmbientPacketReference (P.syndromePlace node member)

/-- Each original full-bank packet wire belongs to the actual full bank. -/
theorem fullNodeBank_mem (p : NativeNodeFullBank) (j : Fin (3*7^v)) :
    P.place (node.fullBankPacket member p,j) ∈ Set.range (P.fullBankPlace node member) := by
  let E := Fintype.equivFin NativeNodeFullBank
  refine ⟨(E p,j),?_⟩
  change P.place (node.fullBankPacket member (E.symm (E p)),j) = _
  rw [Equiv.symm_apply_apply]

/-- All original syndrome wires remain inside the actual full node bank. -/
theorem syndromePlace_subset_fullNodeBank :
    Set.range (P.syndromePlace node member) ⊆ Set.range (P.fullBankPlace node member) := by
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change P.place (node.syndromePacket member i,j) ∈ _
  change P.place (.inr (node,match syndromeSites.symm i with
    | .inl (r,k) => CCZNodeAuxPacket.useOutput (member node k) k r
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
    | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c),j) ∈ _
  cases hi : syndromeSites.symm i with
  | inl p =>
    obtain ⟨r,k⟩ := p
    have h := P.fullNodeBank_mem node member (.inl (k,useBankOutputSlot node member k r)) j
    change P.place (node.useBankPacket member k (useBankOutputSlot node member k r),j) ∈ _ at h
    rw [show node.useBankPacket member k (useBankOutputSlot node member k r) =
      .inr (node,CCZNodeAuxPacket.useOutput (member node k) k r) from node.useWorkingBank_terminal member k r] at h
    exact h
  | inr p =>
    cases p with
    | inl p =>
      exact P.fullNodeBank_mem node member (.inr (.inl p)) j
    | inr p =>
      exact P.fullNodeBank_mem node member (.inr (.inr (.inl p))) j

/-- Everything in the loaded original reference except the fresh
syndrome ancilla coordinates. Its decoder pairs and original inactive
members remain distinct physical coordinates. -/
abbrev OriginalNodeSyndromeSpectators :=
  (Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v) ×
     ((Fin 11 × Fin 2 → Report v) × P.UseOutside node member)

def originalNodeLoadedSpectators (r : P.OriginalNodeLoadedReference node member) :
    P.OriginalNodeSyndromeSpectators node member :=
  (r.1,(fun j => r.2.1 (.inr (.inr j))),r.2.2)

/-- On the actual syndrome output fiber, all previously loaded inactive,
unopened decoder, and outside coordinates remain the same. -/
theorem originalNodeLoadedSpectators_syndromeFiber
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : Qubits ambient) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let r := (ambientPacketBasis (P.syndromePlace node member) x).2
    let y := P.syndromeFiberBase node member r
    P.originalNodeLoadedSpectators node member ((E x).1).2 =
      P.originalNodeLoadedSpectators node member ((E y).1).2 := by
  intro E r y
  let S := P.syndromePlace node member
  have hFiber : (ambientPacketBasis S y).2 = r := by
    let T := ambientPacketBasis S
    change (T (T.symm (0,r))).2 = r
    rw [Equiv.apply_symm_apply]
  have hOutside (j : Fin ambient) (hj : j ∉ Set.range S) : x j = y j := by
    let u : {k : Fin ambient // k ∉ Set.range S} := ⟨j,hj⟩
    exact (ambientPacketBasis_unused S x u).symm.trans
      ((congrFun hFiber.symm u).trans (ambientPacketBasis_unused S y u))
  apply Prod.ext
  · funext i g t z
    change ((E x).1).2.1 i g t z = ((E y).1).2.1 i g t z
    rw [P.originalNodeUseTerminalBasis_inactive,P.originalNodeUseTerminalBasis_inactive,
      P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    let slot := terminalInactiveSlot (member node i) (g,t)
    let p := finProdFinEquiv z
    have hSlot (k : Fin 3) : slot ≠ useBankOutputSlot node member i k :=
      (terminalWork_ne_inactive (member node i) k (g,t)).symm
    have hn : P.place (node.useBankPacket member i slot,p) ∉ Set.range S := by
      have h := (P.useBankRetired_mem_nodeMemory node member i slot hSlot p).1
      rw [P.useBankPlace_packet] at h
      exact h
    exact congrArg packetBit (hOutside _ hn)
  · apply Prod.ext
    · funext j z
      change ((E x).1).2.2.1 (.inr (.inr j)) z = ((E y).1).2.2.1 (.inr (.inr j)) z
      rw [P.originalNodeUseTerminalBasis_fresh,P.originalNodeUseTerminalBasis_fresh,
        P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
      exact congrArg packetBit (hOutside _ (P.decoderResource_outsideSyndrome node member j.1 j.2 z))
    · funext j
      change ((E x).1).2.2.2 j = ((E y).1).2.2.2 j
      rw [P.originalNodeUseTerminalBasis_outside,P.originalNodeUseTerminalBasis_outside,
        ambientPacketBasis_unused,ambientPacketBasis_unused]
      exact hOutside j.val (fun h => j.2 (P.syndromePlace_subset_fullNodeBank node member h))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
