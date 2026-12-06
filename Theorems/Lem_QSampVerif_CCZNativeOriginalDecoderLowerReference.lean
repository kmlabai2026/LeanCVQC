import Theorems.Lem_QSampVerif_CCZNativeOriginalUseDecoderReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedDecoderSpectators

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev In := RegisterBasis v 42 × P.Ref node member
private abbrev Out := OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0

/-- The lower output packets remain distinct physical wires in the
original external reference after both decoder resource endpoints are separated. -/
noncomputable def originalDecoderLowerPlace :
    Fin (14*6) × Fin (3*7^v) ↪ {j // j ∉ Set.range (P.originalDecoderSecondFreshPlace node member)} where
  toFun := P.originalUseLowerDecoderWire node member
  inj' := by
    intro x y h
    have h' := congrArg (Subtype.val ∘ Subtype.val) h
    change P.originalUseLowerPlace node member x = P.originalUseLowerPlace node member y at h'
    exact (P.originalUseLowerPlace node member).injective h'

/-- The final decoder reference after separating the 84 original
retired lower packets at their actual physical addresses. -/
abbrev OriginalDecoderNoLowerReference :=
  RelativePacketReference (P.originalDecoderLowerPlace node member)

noncomputable def originalDecoderLowerBasis :
    P.Ext node member ≃ SyndromeRetiredBank v × P.OriginalDecoderNoLowerReference node member :=
  (relativePacketBasis (P.originalDecoderLowerPlace node member)).trans
    ((Equiv.arrowCongr (finProdFinEquiv : Fin 14 × Fin 6 ≃ Fin (14*6)).symm (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem originalDecoderLowerBasis_at (r : P.Ext node member) (i : Fin 14) (j : Fin 6) :
    (P.originalDecoderLowerBasis node member r).1 (i,j) =
      P.originalUseDecoderLowerBank node member r i j := by
  funext u
  change (relativePacketBasis (P.originalDecoderLowerPlace node member) r).1 (finProdFinEquiv (i,j)) u = _
  rw [relativePacketBasis_placed]
  rfl

theorem originalDecoderLowerBasis_syndrome (a : RegisterBasis v 42) (r : P.Ref node member) :
    (P.originalDecoderLowerBasis node member (P.originalDecoderFullInputBasis node member (a,r)).2.2.2).1 =
      (P.originalUseSyndromeReferenceBasis node member r).1 := by
  funext p
  obtain ⟨i,j⟩ := p
  rw [P.originalDecoderLowerBasis_at]
  have h := congrFun (congrFun (P.originalUseDecoderLowerBank_syndrome node member a r) i) j
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
