import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeSyndromeSpectators
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualCleanInput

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

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member

/-- The original decoder H auxiliary factor on the exact compressed
native spectators, including the original two endpoints of each pair. -/
noncomputable def originalNodeLoadedDecoderAuxiliary
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (t : P.Spectator node member) : ℂ :=
  ∏ g : Fin 11, encryptedHadamardResource v π (keys g).1 (keys g).2
    (t.2.1 (g,0)) (t.2.1 (g,1))

private theorem originalNodeCompressedDecoderFresh_left
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (r : P.Ref node member) (g : Fin 11) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let y := P.syndromeFiberBase node member r
    let D := P.originalDecoderFullInputBasis node member (0,r)
    ((E y).1).2.2.1 (.inr (.inr (g,0))) = (D.1 ⟨g,Nat.zero_le _⟩).2 := by
  intro E y D
  funext p
  rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
  let S := ambientPacketBasis (P.syndromePlace node member)
  let j := P.originalDecoderFirstFreshPlace node member (g,finProdFinEquiv p)
  have hD : (D.1 ⟨g,Nat.zero_le _⟩).2 p = packetBit (r j) :=
    (P.originalDecoderSyndromeBasis_selectedPair node member 0 r g p).2
  rw [hD]
  have hS : (S y).2 = r := congrArg Prod.snd (S.apply_symm_apply (0,r))
  rw [← hS,ambientPacketBasis_unused]
  rfl

private theorem originalNodeCompressedDecoderFresh_right
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (r : P.Ref node member) (g : Fin 11) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let y := P.syndromeFiberBase node member r
    let D := P.originalDecoderFullInputBasis node member (0,r)
    ((E y).1).2.2.1 (.inr (.inr (g,1))) = D.2.2.1 g := by
  intro E y D
  funext p
  rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
  let F := P.originalDecoderFirstFreshPlace node member
  let j := P.originalDecoderSecondFreshPlace node member (g,finProdFinEquiv p)
  let S := ambientPacketBasis (P.syndromePlace node member)
  have hD : D.2.2.1 g p = packetBit ((relativePacketBasis F r).2 j) :=
    P.originalDecoderRetainedBasis_secondFresh node member (P.originalDecoderSyndromeBasis node member (0,r)).2 g p
  rw [hD]
  change _ = packetBit (r j.val)
  have hS : (S y).2 = r := congrArg Prod.snd (S.apply_symm_apply (0,r))
  rw [← hS,ambientPacketBasis_unused]
  rfl

/-- The unopened original decoder H factors reappear exactly at their
actual decoder packet coordinates when the syndrome reference is recharted. -/
theorem originalNodeLoadedDecoderAuxiliary_syndrome
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (r : P.Ref node member) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let y := P.syndromeFiberBase node member r
    let D := P.originalDecoderFullInputBasis node member (0,r)
    P.originalNodeLoadedDecoderAuxiliary node member π keys
      (P.originalNodeLoadedSpectators node member ((E y).1).2) =
        ∏ g : Fin 11, encryptedHadamardResource v π (keys g).1 (keys g).2
          (D.1 ⟨g,Nat.zero_le _⟩).2 (D.2.2.1 g) := by
  intro E y D
  unfold originalNodeLoadedDecoderAuxiliary
  apply Finset.prod_congr rfl
  intro g _
  change encryptedHadamardResource v π (keys g).1 (keys g).2
    (((E y).1).2.2.1 (.inr (.inr (g,0)))) (((E y).1).2.2.1 (.inr (.inr (g,1)))) = _
  rw [P.originalNodeCompressedDecoderFresh_left,P.originalNodeCompressedDecoderFresh_right]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
