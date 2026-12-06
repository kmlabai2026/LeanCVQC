import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderUniformPullback
import Theorems.Lem_QSampVerif_CCZNativeOriginalParentReference

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Fresh (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11
private abbrev Check (v : ℕ) := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)

/-- Rechart the compressed use reference into its original syndrome
check and decoder supplies, keeping the other live wires in place. -/
noncomputable def originalNodeLoadedFreshBasis :
    P.Load node member ≃ (Check v × Fresh v) × P.Passive node member :=
  let S := P.originalNodeLoadedSyndromeSplit node member
  let D := decoderFreshPairBasis v
  let E : P.OriginalNodeSyndromeSpectators node member ≃ Fresh v × P.Passive node member :=
    ⟨fun r => (D r.2.1,r.1,r.2.2),fun r => (r.2.1,D.symm r.1,r.2.2),
      fun r => by simp only [Equiv.symm_apply_apply,Prod.eta],
      fun r => by simp only [Equiv.apply_symm_apply,Prod.eta]⟩
  S.trans (((Equiv.refl _).prodCongr E).trans (Equiv.prodAssoc _ _ _).symm)

/-- The two physical stage charts agree on the carried lower reports,
untouched reference qubits and both decoder supply endpoints. -/
theorem originalNodeUseTailReferenceChart_at
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let F := P.originalNodeLoadedFreshBasis node member
    let N := nativeUseLayerSyndromeBankEquiv (Ref := P.Load node member) v split tr
    let C := ambientPacketBasis (P.syndromePlace node member)
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let L := P.originalDecoderLowerBasis node member
    let A := P.originalNodeParentReferenceEquiv node member split tr
    let D := syndromeRegisterBasis (Report v) (C x).1
    let B := (F (E x).1.2).1
    ((N (E x).1).1,B.1,(N (E x).1).2.1,B.2,(E x).2,(F (E x).1.2).2) =
      (D.1,D.2,(L (J (C x).2).2).1,(J (C x).2).1,(A (L (J (C x).2).2).2).1,
        (A (L (J (C x).2).2).2).2) := by
  intro E F N C J L A D B
  let r := (C x).2
  let y := P.syndromeFiberBase node member r
  have hy : (C y).2 = r := by
    change (C (C.symm (0,r))).2 = r
    rw [C.apply_symm_apply]
  have hData : (N (E x).1).1 = D.1 :=
    P.originalNodeUseTerminalBasis_syndromeData node member split tr x
  have hCheck : B.1 = D.2 := by
    apply Prod.ext
    · funext j k
      exact P.originalNodeUseTerminalBasis_checkX node member split tr x j k
    · funext j k
      exact P.originalNodeUseTerminalBasis_checkZ node member split tr x j k
  have hLower : (N (E x).1).2.1 = (L (J r).2).1 := by
    exact (P.originalNodeCompressedSyndromeBasis_lower node member split tr x).trans
      (P.originalDecoderLowerBasis_syndrome node member 0 r).symm
  have hLoaded := P.originalNodeLoadedSpectators_syndromeFiber node member split tr x
  dsimp only at hLoaded
  have hFresh : B.2 = (J r).1 := by
    change decoderFreshPairBasis v (P.originalNodeLoadedSpectators node member (E x).1.2).2.1 = _
    rw [hLoaded]
    apply Prod.ext
    · funext g p
      change ((E y).1).2.2.1 (.inr (.inr (g,0))) p = (J r).1.1 g p
      rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
      let j := P.originalDecoderFirstFreshPlace node member (g,finProdFinEquiv p)
      have hu : (J r).1.1 g p = packetBit (r j) := relativePacketBasis_placed _ _ _ _
      rw [hu,← hy,ambientPacketBasis_unused]
      rfl
    · funext g p
      change ((E y).1).2.2.1 (.inr (.inr (g,1))) p = (J r).1.2 g p
      rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
      let j := P.originalDecoderSecondFreshPlace node member (g,finProdFinEquiv p)
      have hu : (J r).1.2 g p = packetBit (r j.val) := relativePacketBasis_placed _ _ _ _
      rw [hu,← hy,ambientPacketBasis_unused]
      rfl
  have hA := P.originalNodeParentReferenceEquiv_at node member split tr r
  dsimp only at hA
  have hRaw : (E x).2 = (A (L (J r).2).2).1 :=
    (P.originalNodeUseTerminalBasis_rawFiber node member split tr x).trans (congrArg Prod.fst hA).symm
  have hPassive : (F (E x).1.2).2 = (A (L (J r).2).2).2 := by
    have hh := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
    dsimp only at hh
    change ((P.originalNodeLoadedSpectators node member (E x).1.2).1,
      (P.originalNodeLoadedSpectators node member (E x).1.2).2.2) = _
    rw [hLoaded]
    exact hh.trans (congrArg Prod.snd hA).symm
  exact Prod.ext hData (Prod.ext hCheck (Prod.ext hLower (Prod.ext hFresh (Prod.ext hRaw hPassive))))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
