import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedDecoderFresh
import Theorems.Lem_QSampVerif_CCZNativeOriginalUseDecoderReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderInput

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Passive := (Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v) ×
  AmbientPacketReference (P.fullBankPlace node member)

/-- Separate both original decoder resource endpoints from the
unchanged external wires of the syndrome reference. -/
noncomputable def originalNodeSyndromeDecoderExternalBasis :
    P.Ref node member ≃ (RegisterBasis v 11 × RegisterBasis v 11) × P.Ext node member :=
  (relativePacketBasis (P.originalDecoderFirstFreshPlace node member)).trans
    (((Equiv.refl _).prodCongr (relativePacketBasis (P.originalDecoderSecondFreshPlace node member))).trans
      (Equiv.prodAssoc _ _ _).symm)

theorem originalNodeSyndromeDecoderExternalBasis_at
    (r : P.Ref node member) (j : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)})
    (h₁ : j ∉ Set.range (P.originalDecoderFirstFreshPlace node member))
    (h₂ : (⟨j,h₁⟩ : {j // j ∉ Set.range (P.originalDecoderFirstFreshPlace node member)}) ∉
      Set.range (P.originalDecoderSecondFreshPlace node member)) :
    (P.originalNodeSyndromeDecoderExternalBasis node member r).2 ⟨⟨j,h₁⟩,h₂⟩ = r j := rfl

private theorem originalDecoderFresh_mem_fullNodeBank (g : Fin 11) (s : Fin 2) (p : Fin (3*7^v)) :
    P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),p) ∈ Set.range (P.fullBankPlace node member) :=
  P.fullNodeBank_mem node member (.inr (.inr (.inr (g,s)))) p

/-- The untouched alternate members and the original outside wires of
the loaded node, with the fresh decoder pairs supplied separately. -/
abbrev OriginalNodePassiveSpectators := P.Passive node member

/-- Read the original untouched spectators in the decoder reference,
with both original decoder H endpoints separated. -/
noncomputable def originalNodeDecoderPassiveSpectators
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (t : P.Ext node member) :
    P.OriginalNodePassiveSpectators node member :=
  let E := P.originalNodeUseTerminalBasis node member split tr
  let r := (P.originalNodeSyndromeDecoderExternalBasis node member).symm ((0,0),t)
  let x := ((E (P.syndromeFiberBase node member r)).1).2
  (x.1,x.2.2)

/-- Recharting the original syndrome reference into decoder coordinates
does not move the unopened alternate members or any outside wire. -/
theorem originalNodeDecoderPassiveSpectators_syndrome
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (r : P.Ref node member) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let y := P.syndromeFiberBase node member r
    let D := P.originalDecoderFullInputBasis node member (0,r)
    let t := ((E y).1).2
    (t.1,t.2.2) = P.originalNodeDecoderPassiveSpectators node member split tr D.2.2.2 := by
  intro E y D t
  let B := P.originalNodeSyndromeDecoderExternalBasis node member
  let r' := B.symm ((0,0),(B r).2)
  let z := P.syndromeFiberBase node member r'
  let S := ambientPacketBasis (P.syndromePlace node member)
  let J₁ := P.originalDecoderFirstFreshPlace node member
  let J₂ := P.originalDecoderSecondFreshPlace node member
  have hR : (B r').2 = (B r).2 := by
    change (B (B.symm ((0,0),(B r).2))).2 = (B r).2
    rw [Equiv.apply_symm_apply]
  have hY : (S y).2 = r := congrArg Prod.snd (S.apply_symm_apply (0,r))
  have hZ : (S z).2 = r' := congrArg Prod.snd (S.apply_symm_apply (0,r'))
  have hOutside (j : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)})
      (h₁ : j ∉ Set.range J₁) (h₂ : (⟨j,h₁⟩ : {j // j ∉ Set.range J₁}) ∉ Set.range J₂) :
      y j.val = z j.val := by
    rw [← ambientPacketBasis_unused _ y j,← ambientPacketBasis_unused _ z j,hY,hZ]
    let u : {j // j ∉ Set.range J₂} := ⟨⟨j,h₁⟩,h₂⟩
    exact (P.originalNodeSyndromeDecoderExternalBasis_at node member r j h₁ h₂).symm.trans
      ((congrFun hR.symm u).trans (P.originalNodeSyndromeDecoderExternalBasis_at node member r' j h₁ h₂))
  have hKeep (j : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)})
      (h : ∀ (g : Fin 11) (s : Fin 2) (p : Fin (3*7^v)), j.val ≠ P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),p)) :
      y j.val = z j.val := by
    have h₁ : j ∉ Set.range J₁ := by
      rintro ⟨⟨g,p⟩,he⟩
      exact h g 0 p (congrArg Subtype.val he.symm)
    have h₂ : (⟨j,h₁⟩ : {j // j ∉ Set.range J₁}) ∉ Set.range J₂ := by
      rintro ⟨⟨g,p⟩,he⟩
      exact h g 1 p (congrArg (Subtype.val ∘ Subtype.val) he.symm)
    exact hOutside j h₁ h₂
  change (((E y).1).2.1,((E y).1).2.2.2) = (((E z).1).2.1,((E z).1).2.2.2)
  apply Prod.ext
  · funext i g s u
    change ((E y).1).2.1 i g s u = ((E z).1).2.1 i g s u
    rw [P.originalNodeUseTerminalBasis_inactive,P.originalNodeUseTerminalBasis_inactive,
      P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    let slot := terminalInactiveSlot (member node i) (g,s)
    let p := finProdFinEquiv u
    have hSlot (k : Fin 3) : slot ≠ useBankOutputSlot node member i k :=
      (terminalWork_ne_inactive (member node i) k (g,s)).symm
    have hSyn : P.place (node.useBankPacket member i slot,p) ∉ Set.range (P.syndromePlace node member) := by
      have h := (P.useBankRetired_mem_nodeMemory node member i slot hSlot p).1
      rw [P.useBankPlace_packet] at h
      exact h
    let j : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)} :=
      ⟨P.place (node.useBankPacket member i slot,p),hSyn⟩
    change packetBit (y j.val) = packetBit (z j.val)
    apply congrArg packetBit
    apply hKeep j
    intro k b p' h
    exact useBankPacket_ne_postUseFresh node member i slot (.inr (.inr (k,b)))
      (congrArg Prod.fst (P.place.injective h))
  · funext j
    change ((E y).1).2.2.2 j = ((E z).1).2.2.2 j
    rw [P.originalNodeUseTerminalBasis_outside,P.originalNodeUseTerminalBasis_outside,
      ambientPacketBasis_unused,ambientPacketBasis_unused]
    have hSyn : j.val ∉ Set.range (P.syndromePlace node member) := fun h =>
      j.2 (P.syndromePlace_subset_fullNodeBank node member h)
    let u : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)} := ⟨j.val,hSyn⟩
    apply hKeep u
    intro g s p h
    exact j.2 (h.symm ▸ P.originalDecoderFresh_mem_fullNodeBank node member g s p)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
