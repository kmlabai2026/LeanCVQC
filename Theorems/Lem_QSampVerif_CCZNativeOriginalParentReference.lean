import Theorems.Lem_QSampVerif_CCZNativeOriginalLowerKeyTransport
import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedDecoderFresh

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Pair (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11
private abbrev Active (v : ℕ) := SyndromeRetiredBank v × Pair v
private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v

private def decoderFreshPairBasis (v : ℕ) : (Fin 11 × Fin 2 → Report v) ≃ Pair v where
  toFun f := (fun j => f (j,0),fun j => f (j,1))
  invFun p a := Fin.cases (p.1 a.1) (fun _ => p.2 a.1) a.2
  left_inv f := by
    funext a
    obtain ⟨i,j⟩ := a
    fin_cases j <;> rfl
  right_inv _ := rfl

private noncomputable def originalNodeUsePassiveChart
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    P.Ref node member ≃ Active v × (Raw v × P.Passive node member) :=
  let E := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  let F := decoderFreshPairBasis v
  let reorder : P.OriginalNodeSyndromeResidual node member ≃ Active v × (Raw v × P.Passive node member) :=
    ⟨fun x => ((x.1,F x.2.1.2.1),x.2.2,(x.2.1.1,x.2.1.2.2)),
     fun x => (x.1.1,(x.2.2.1,F.symm x.1.2,x.2.2.2),x.2.1),
     fun x => by simp only [Equiv.symm_apply_apply,Prod.eta],
     fun x => by simp only [Equiv.apply_symm_apply,Prod.eta]⟩
  E.trans reorder

private noncomputable def originalNodeDecoderPassiveChart :
    P.Ref node member ≃ Active v × P.Rest node member :=
  let E := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let swap : Pair v × (SyndromeRetiredBank v × P.Rest node member) ≃ Active v × P.Rest node member :=
    ⟨fun x => ((x.2.1,x.1),x.2.2),fun x => (x.1.2,x.1.1,x.2),fun _ => rfl,fun _ => rfl⟩
  E.trans (((Equiv.refl _).prodCongr L).trans swap)

private theorem originalNodePassiveCharts_agree
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (r : P.Ref node member) :
    (P.originalNodeUsePassiveChart node member split tr r).1 =
      (P.originalNodeDecoderPassiveChart node member r).1 := by
  let E := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let y := P.syndromeFiberBase node member r
  let S := ambientPacketBasis (P.syndromePlace node member)
  let F := P.originalNodeUseTerminalBasis node member split tr
  have hR : (S y).2 = r := congrArg Prod.snd (S.apply_symm_apply (0,r))
  change ((E r).1,decoderFreshPairBasis v (E r).2.1.2.1) = ((L (J r).2).1,(J r).1)
  apply Prod.ext
  · have h₁ := P.originalNodeCompressedSyndromeBasis_lower node member split tr y
    change (E r).1 = (P.originalUseSyndromeReferenceBasis node member (S y).2).1 at h₁
    rw [hR] at h₁
    exact h₁.trans (P.originalDecoderLowerBasis_syndrome node member 0 r).symm
  · apply Prod.ext
    · funext g p
      change ((F y).1).2.2.1 (.inr (.inr (g,0))) p = (J r).1.1 g p
      rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
      let j := P.originalDecoderFirstFreshPlace node member (g,finProdFinEquiv p)
      have hFirst : (J r).1.1 g p = packetBit (r j) := relativePacketBasis_placed _ _ _ _
      rw [hFirst,← hR,ambientPacketBasis_unused]
      rfl
    · funext g p
      change ((F y).1).2.2.1 (.inr (.inr (g,1))) p = (J r).1.2 g p
      rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
      let j := P.originalDecoderSecondFreshPlace node member (g,finProdFinEquiv p)
      have hSecond : (J r).1.2 g p = packetBit (r j.val) := relativePacketBasis_placed _ _ _ _
      rw [hSecond,← hR,ambientPacketBasis_unused]
      rfl

private noncomputable def productSecondEquiv {A B C D : Type*} (z : B)
    (E : A ≃ B × C) (F : A ≃ B × D) (h : ∀ a, (E a).1 = (F a).1) : C ≃ D where
  toFun c := (F (E.symm (z,c))).2
  invFun d := (E (F.symm (z,d))).2
  left_inv c := by
    let a := E.symm (z,c)
    have h₁ : (F a).1 = z := (h a).symm.trans (congrArg Prod.fst (E.apply_symm_apply (z,c)))
    have hF : F a = (z,(F a).2) := Prod.ext h₁ rfl
    change (E (F.symm (z,(F a).2))).2 = c
    rw [← hF,F.symm_apply_apply]
    exact congrArg Prod.snd (E.apply_symm_apply (z,c))
  right_inv d := by
    let a := F.symm (z,d)
    have h₁ : (E a).1 = z := (h a).trans (congrArg Prod.fst (F.apply_symm_apply (z,d)))
    have hE : E a = (z,(E a).2) := Prod.ext h₁ rfl
    change (F (E.symm (z,(E a).2))).2 = d
    rw [← hE,E.symm_apply_apply]
    exact congrArg Prod.snd (F.apply_symm_apply (z,d))

/-- The decoder's remaining physical reference consists of the exact
140-use report directions and the original unopened passive reference.
The chosen chart resets the already separated lower and H endpoints. -/
noncomputable def originalNodeParentReferenceEquiv
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    P.Rest node member ≃ Raw v × P.Passive node member :=
  productSecondEquiv (0 : Active v) (P.originalNodeDecoderPassiveChart node member)
    (P.originalNodeUsePassiveChart node member split tr)
    (fun r => (P.originalNodePassiveCharts_agree node member split tr r).symm)


private theorem originalNodeUsePassiveChart_sameDecoderReference
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (r t : P.Ref node member)
    (h : (P.originalNodeSyndromeDecoderExternalBasis node member r).2 =
      (P.originalNodeSyndromeDecoderExternalBasis node member t).2) :
    (P.originalNodeUsePassiveChart node member split tr r).2 =
      (P.originalNodeUsePassiveChart node member split tr t).2 := by
  let F := P.originalNodeUseTerminalBasis node member split tr
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let S := ambientPacketBasis (P.syndromePlace node member)
  let x := P.syndromeFiberBase node member r
  let y := P.syndromeFiberBase node member t
  change ((F x).2,((F x).1.2.1,(F x).1.2.2.2)) = ((F y).2,((F y).1.2.1,(F y).1.2.2.2))
  apply Prod.ext
  · funext i s j p
    change (F x).2 i s j p = (F y).2 i s j p
    rw [P.originalNodeUseTerminalBasis_raw,P.originalNodeUseTerminalBasis_raw,P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    let slot := nativeLocalUseRole split tr (member node i) i s ((cczUseReadWord s).get j)
    let w := finProdFinEquiv p
    have hSlot (k : Fin 3) : slot ≠ useBankOutputSlot node member i k :=
      terminalRaw_ne_work split tr (member node i) i ⟨s,j⟩ k
    have hNot : P.place (node.useBankPacket member i slot,w) ∉ Set.range (P.syndromePlace node member) := by
      have ht := (P.useBankRetired_mem_nodeMemory node member i slot hSlot w).1
      rw [P.useBankPlace_packet] at ht
      exact ht
    let a : {k : Fin ambient // k ∉ Set.range (P.syndromePlace node member)} := ⟨P.place (node.useBankPacket member i slot,w),hNot⟩
    let J₁ := P.originalDecoderFirstFreshPlace node member
    let J₂ := P.originalDecoderSecondFreshPlace node member
    have hFresh (g : Fin 11) (k : Fin 2) (u : Fin (3*7^v)) :
        P.place (.inr (node,CCZNodeAuxPacket.decoderH g k),u) ≠ a.val := by
      intro ha
      exact useBankPacket_ne_postUseFresh node member i slot (.inr (.inr (g,k)))
        (congrArg Prod.fst (P.place.injective ha.symm))
    have h₁ : a ∉ Set.range J₁ := by
      rintro ⟨⟨g,u⟩,ha⟩
      exact hFresh g 0 u (congrArg Subtype.val ha)
    have h₂ : (⟨a,h₁⟩ : {j // j ∉ Set.range J₁}) ∉ Set.range J₂ := by
      rintro ⟨⟨g,u⟩,ha⟩
      exact hFresh g 1 u (congrArg (Subtype.val ∘ Subtype.val) ha)
    let z := (⟨⟨a,h₁⟩,h₂⟩ : {j // j ∉ Set.range J₂})
    have hxy : r a = t a :=
      (P.originalNodeSyndromeDecoderExternalBasis_at node member r a h₁ h₂).symm.trans
        ((congrFun h z).trans (P.originalNodeSyndromeDecoderExternalBasis_at node member t a h₁ h₂))
    change packetBit (x a.val) = packetBit (y a.val)
    apply congrArg packetBit
    rw [← ambientPacketBasis_unused _ x a,← ambientPacketBasis_unused _ y a]
    have hx : (S x).2 = r := congrArg Prod.snd (S.apply_symm_apply (0,r))
    have hy : (S y).2 = t := congrArg Prod.snd (S.apply_symm_apply (0,t))
    rw [hx,hy]
    exact hxy
  · have h₁ := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
    have h₂ := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr t
    dsimp only at h₁ h₂
    change ((F x).1.2.1,(F x).1.2.2.2) = P.originalNodeDecoderPassiveSpectators node member split tr (J r).2 at h₁
    change ((F y).1.2.1,(F y).1.2.2.2) = P.originalNodeDecoderPassiveSpectators node member split tr (J t).2 at h₂
    exact h₁.trans ((congrArg (P.originalNodeDecoderPassiveSpectators node member split tr) h).trans h₂.symm)

/-- The actual use replies survive only as their fixed physical basis
label. The passive input agrees with the decoder's external projection
at every original lower and fresh endpoint value. -/
theorem originalNodeParentReferenceEquiv_at
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (r : P.Ref node member) :
    let F := P.originalNodeUseTerminalBasis node member split tr
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let L := P.originalDecoderLowerBasis node member
    P.originalNodeParentReferenceEquiv node member split tr (L (J r).2).2 =
      ((F (P.syndromeFiberBase node member r)).2,P.originalNodeDecoderPassiveSpectators node member split tr (J r).2) := by
  intro F J L
  let E := P.originalNodeUsePassiveChart node member split tr
  let D := P.originalNodeDecoderPassiveChart node member
  let r' := D.symm (0,(L (J r).2).2)
  let r'' := J.symm (0,(J r).2)
  have hD : D r' = (0,(L (J r).2).2) := D.apply_symm_apply _
  have hJ : J r'' = (0,(J r).2) := J.apply_symm_apply _
  have hD₁ : (J r').1 = 0 := congrArg (fun x => x.1.2) hD
  have hD₂ := congrArg (Prod.snd : Active v × P.Rest node member → P.Rest node member) hD
  change (L (J r').2).2 = (L (J r).2).2 at hD₂
  have hJ₁ : (J r'').1 = 0 := congrArg Prod.fst hJ
  have hJ₂ := congrArg (Prod.snd : Pair v × P.Ext node member → P.Ext node member) hJ
  change (J r'').2 = (J r).2 at hJ₂
  have h : (P.originalUseSyndromeReferenceBasis node member r').2 =
      (P.originalUseSyndromeReferenceBasis node member r'').2 := by
    apply (P.originalSyndromeLowerFreshComplement_eq_iff node member r' r'').2
    change (J r').1 = (J r'').1 ∧ (L (J r').2).2 = (L (J r'').2).2
    exact ⟨hD₁.trans hJ₁.symm,hD₂.trans (congrArg (Prod.snd ∘ L) hJ₂.symm)⟩
  have hE : (E r').2 = (E r'').2 := by
    let A := P.originalNodeCompressedSyndromeResidualBasis node member split tr
    let rest (x : P.OriginalNodeSyndromeSpectators node member × Raw v) := (x.2,x.1.1,x.1.2.2)
    have hC : (A r').2 = (A r'').2 := P.originalNodeCompressedSyndromeResidualBasis_second node member split tr r' r'' h
    exact congrArg rest hC
  have hE' : (E r'').2 = (E r).2 :=
    P.originalNodeUsePassiveChart_sameDecoderReference node member split tr r'' r hJ₂
  have hPassive := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
  dsimp only at hPassive
  exact hE.trans (hE'.trans (congrArg (fun a => ((F (P.syndromeFiberBase node member r)).2,a)) hPassive))


/-- The clear reference after lower retirement is exactly the original
passive amplitude at its own physical addresses. -/
theorem originalNodeParentReference_passive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (l : SyndromeRetiredBank v) (r : P.Rest node member) :
    let L := P.originalDecoderLowerBasis node member
    P.originalNodeDecoderPassiveSpectators node member split tr (L.symm (l,r)) =
      (P.originalNodeParentReferenceEquiv node member split tr r).2 := by
  intro L
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let t := J.symm (0,L.symm (l,r))
  have hJ : (J t).2 = L.symm (l,r) := congrArg
    (Prod.snd : Pair v × P.Ext node member → P.Ext node member) (J.apply_symm_apply (0,L.symm (l,r)))
  have h := P.originalNodeParentReferenceEquiv_at node member split tr t
  dsimp only at h
  change P.originalNodeParentReferenceEquiv node member split tr (L (J t).2).2 = _ at h
  rw [hJ,L.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm

/-- Restoring the retired lower basis word reads back exactly the
original lower coordinates on the designated invocation. -/
theorem originalNodeParentReference_lower
    (l : SyndromeRetiredBank v) (r : P.Rest node member) (i : Fin 14) (j : Fin 6) :
    let L := P.originalDecoderLowerBasis node member
    P.originalUseDecoderLowerBank node member (L.symm (l,r)) i j = l (i,j) := by
  intro L
  exact (P.originalDecoderLowerBasis_at node member (L.symm (l,r)) i j).symm.trans
    (congrFun (congrArg Prod.fst (L.apply_symm_apply (l,r))) (i,j))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
