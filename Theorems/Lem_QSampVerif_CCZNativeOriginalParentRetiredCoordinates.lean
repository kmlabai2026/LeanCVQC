import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryParentOutside
import Theorems.Lem_QSampVerif_CCZNativeTreeRetired

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 11800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker
noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem originalNodeRetiredParent_use
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.1 =
      (P.originalNodeUseTerminalBasis node member split tr x).2 := by
  let S := ambientPacketBasis (P.syndromePlace node member)
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let A := P.originalNodeParentReferenceEquiv node member split tr
  change (A (L (J (S x).2).2).2).1 = _
  have h := congrArg Prod.fst (P.originalNodeParentReferenceEquiv_at node member split tr (S x).2)
  dsimp only at h
  exact h.trans (P.originalNodeUseTerminalBasis_rawFiber node member split tr x).symm

private theorem originalNodeRetiredParent_useInactive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeRetiredParentPlacement node member split tr x).1.2.1 =
      (P.originalNodeUseTerminalBasis node member split tr x).1.2.1 := by
  let C := ambientPacketBasis (P.syndromePlace node member)
  let E := P.originalNodeUseTerminalBasis node member split tr
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let A := P.originalNodeParentReferenceEquiv node member split tr
  let r := (C x).2
  have hRef := P.originalNodeParentReferenceEquiv_at node member split tr r
  dsimp only at hRef
  have hPassive := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
  dsimp only at hPassive
  have hLoaded := P.originalNodeLoadedSpectators_syndromeFiber node member split tr x
  dsimp only at hLoaded
  change (A (L (J r).2).2).2.1 = (E x).1.2.1
  exact (congrArg (fun a => a.2.1) hRef).trans
    ((congrArg Prod.fst hPassive).symm.trans (congrArg Prod.fst hLoaded).symm)

private theorem originalNodeRetiredParent_syndrome
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.2.1.1 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2.2.1.1 := by
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let S := ambientPacketBasis (P.syndromePlace node member)
  let F := syndromeRegisterBasis (Report v)
  change (F (S x).1).2 = (F (S y).1).2
  have hs := P.syndrome_retired_congr node member h
  rw [P.syndromeBasisReport_eq,P.syndromeBasisReport_eq] at hs
  exact Prod.ext (congrArg Prod.snd hs) (congrArg Prod.fst hs)

private theorem originalNodeRetiredParent_bellAt
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient)
    (g : OriginalDecoderRemaining 0) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.2.1.2 g =
      P.decoderBasisBellReport node member g.1 x := by
  let S := ambientPacketBasis (P.syndromePlace node member)
  let a := (syndromeRegisterBasis (Report v) (S x).1).1
  let r := (S x).2
  let j := g.1
  let d := P.originalDecoderFullInputBasis node member (a,r)
  change d.1 g = _
  let u : Positions v := ⟨0,0⟩
  have hLeft : (d.1 g).1 = a (decoderHData j) :=
    (P.originalDecoderSyndromeBasis_selectedPair node member a r j u).1
  have hRight (p : Positions v) : (d.1 g).2 p =
      packetBit (r (P.originalDecoderFirstFreshPlace node member (j,finProdFinEquiv p))) :=
    (P.originalDecoderSyndromeBasis_selectedPair node member a r j p).2
  change d.1 g = ((ambientPacketBasis (P.decoderBellPlace node member j) x).1 0,
    (ambientPacketBasis (P.decoderBellPlace node member j) x).1 1)
  apply Prod.ext
  · rw [hLeft]
    have hData := P.syndromeData_eq_decoderWorking node member x
    change a = _ at hData
    rw [hData]
    funext p
    let q := P.decoderBellPlace node member j
    change P.decoderPacketReport x (node.decoderWorkingPackets member 0 (decoderHData j)) p =
      (ambientPacketBasis q x).1 0 p
    rw [ambientPacketBasis_used,node.decoderWorkingPackets_zero]
    have hPacket : node.decoderInputPacket member (decoderHData j) = cczDecoderBellPacket node member j 0 := by
      let b := decoderHadamardWire j
      unfold decoderHData
      change node.syndromePacket member (syndromeDataSite (finProdFinEquiv.symm (finProdFinEquiv b)).1
        (finProdFinEquiv.symm (finProdFinEquiv b)).2) = _
      rw [Equiv.symm_apply_apply]
      change _ = Sum.inr (node,(cczDecoderBellPacketChoice j 0).selected (member node))
      rw [cczDecoderBellPacketChoice_data]
      change node.syndromePacket member (syndromeSites (.inl b)) = _
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inl b)) with
        | .inl (i,k) => CCZNodeAuxPacket.useOutput (member node k) k i
        | .inr (.inl (i,c)) => CCZNodeAuxPacket.checkX i c
        | .inr (.inr (i,c)) => CCZNodeAuxPacket.checkZ i c) = _
      rw [Equiv.symm_apply_apply]
    rw [hPacket]
    rfl
  · funext p
    rw [hRight]
    let w := P.originalDecoderFirstFreshPlace node member (j,finProdFinEquiv p)
    have hr : r w = x w.val := ambientPacketBasis_unused (P.syndromePlace node member) x w
    let q := P.decoderBellPlace node member j
    change packetBit (r w) = (ambientPacketBasis q x).1 1 p
    rw [hr,ambientPacketBasis_used]
    apply congrArg (packetBit ∘ x)
    change P.place (.inr (node,CCZNodeAuxPacket.decoderH j 0),finProdFinEquiv p) =
      P.place (cczDecoderBellPacket node member j 1,finProdFinEquiv p)
    apply congrArg (fun a : CCZTreePacket depth => P.place (a,finProdFinEquiv p))
    change Sum.inr (node,CCZNodeAuxPacket.decoderH j 0) =
      Sum.inr (node,(cczDecoderBellPacketChoice j 1).selected (member node))
    rw [cczDecoderBellPacketChoice_first]

private theorem originalNodeRetiredParent_decoderInactive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.2.2.1 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2.2.2.1 := by
  let C := originalDecoderActiveBasis v (P.OriginalDecoderExternalReference node member)
  let E := P.originalNodeDecoderTerminalBasis node member
  let W := originalDecoderInactiveWorkingEquiv
  have hWork (z : Qubits ambient) : originalDecoderWorkingOutput (E z).1 =
      P.decoderWorkingReport node member 11 z := by
    let S := ambientPacketBasis (P.syndromePlace node member)
    let a (j : Fin 42) := P.decoderPacketReport z (node.decoderWorkingPackets member 0 j)
    have hData := P.syndromeData_eq_decoderWorking node member z
    change (syndromeRegisterBasis (Report v) (S z).1).1 = a at hData
    change originalDecoderWorkingOutput
      (P.originalDecoderFullInputBasis node member ((syndromeRegisterBasis (Report v) (S z).1).1,(S z).2)).2 = _
    rw [hData]
    exact P.originalDecoderWorkingOutput_physical node member z
  have hSlice (z : Qubits ambient) :
      (C (E z).1).1 ∘ W.symm =
        (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 z)).2 :=
    (originalDecoderActiveBasis_inactive (E z).1).trans
      (congrArg (fun b => (selectedRegister firstCandidateAddress (Report v) b).2) (hWork z))
  change (C (E x).1).1 = (C (E y).1).1
  funext i
  have hRet := (hSlice x).trans ((P.decoderTail_retired_congr node member h).trans (hSlice y).symm)
  have hAt := congrFun hRet (W i)
  change (C (E x).1).1 (W.symm (W i)) = (C (E y).1).1 (W.symm (W i)) at hAt
  rw [Equiv.symm_apply_apply] at hAt
  exact hAt

private theorem originalNodeRetiredParent_lower
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.2.2.2 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2.2.2.2 := by
  let S := ambientPacketBasis (P.syndromePlace node member)
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let F := P.originalUseSyndromeReferenceBasis node member
  have hLow (z : Qubits ambient) : (L (J (S z).2).2).1 = (F (S z).2).1 :=
    P.originalDecoderLowerBasis_syndrome node member 0 (S z).2
  change (L (J (S x).2).2).1 = (L (J (S y).2).2).1
  rw [hLow x,hLow y]
  ext i p
  obtain ⟨j,k⟩ := i
  obtain ⟨⟨g,r⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).surjective k
  have hx := congrFun (P.originalUseSyndromeReferenceBasis_lower node member x j g r) p
  have hy := congrFun (P.originalUseSyndromeReferenceBasis_lower node member y j g r) p
  change (F (S x).2).1 (j,finProdFinEquiv (g,r)) p = _ at hx
  change (F (S y).2).1 (j,finProdFinEquiv (g,r)) p = _ at hy
  rw [hx,hy]
  unfold useBankLowerReport
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  apply congrArg packetBit
  let a := useBankLowerSlot (member node j) g r
  have hRet := h _ (finProdFinEquiv p) (node.unusedUseBank_mem_retired member j a (fun w =>
    (terminalWork_ne_lower (member node j) w (g,r)).symm))
  simpa only [a,P.useBankPlace_packet] using hRet

/-- All original retired reports depend only on wires that remain
outside the support of every subsequent node. -/
theorem originalNodeRetiredParentPlacement_reports_congr
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2 := by
  let E := P.originalNodeRetiredParentPlacement node member split tr
  have hUse : (E x).2.1 = (E y).2.1 := by
    change (P.originalNodeRetiredParentPlacement node member split tr x).2.1 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2.1
    rw [P.originalNodeRetiredParent_use,P.originalNodeRetiredParent_use]
    funext i s j p
    rw [P.originalNodeUseTerminalBasis_raw,P.originalNodeUseTerminalBasis_raw,
      P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    let a := nativeLocalUseRole split tr (member node i) i s ((cczUseReadWord s).get j)
    exact congrArg packetBit (h _ _ (node.unusedUseBank_mem_retired member i a (fun w =>
      terminalRaw_ne_work split tr (member node i) i ⟨s,j⟩ w)))
  have hBell : (E x).2.2.1.2 = (E y).2.2.1.2 := by
    funext g
    exact (P.originalNodeRetiredParent_bellAt node member split tr x g).trans
      ((P.decoderBell_retired_congr node member h g.1).trans
        (P.originalNodeRetiredParent_bellAt node member split tr y g).symm)
  exact Prod.ext hUse (Prod.ext (Prod.ext
    (P.originalNodeRetiredParent_syndrome node member split tr h) hBell)
    (Prod.ext (P.originalNodeRetiredParent_decoderInactive node member split tr h)
      (P.originalNodeRetiredParent_lower node member split tr h)))

/-- The unused prepared alternatives remain outside the subsequent
node along with both original retired readout banks. -/
theorem originalNodeRetiredParentPlacement_unused_congr
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).1.2.1 =
      (P.originalNodeRetiredParentPlacement node member split tr y).1.2.1 := by
  rw [P.originalNodeRetiredParent_useInactive,P.originalNodeRetiredParent_useInactive]
  funext i g s p
  rw [P.originalNodeUseTerminalBasis_inactive,P.originalNodeUseTerminalBasis_inactive,
    P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
  let a := terminalInactiveSlot (member node i) (g,s)
  exact congrArg packetBit (h _ _ (node.unusedUseBank_mem_retired member i a (fun w =>
    (terminalWork_ne_inactive (member node i) w (g,s)).symm)))

end
end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
