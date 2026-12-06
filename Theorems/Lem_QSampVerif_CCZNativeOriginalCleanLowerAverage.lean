import Theorems.Lem_QSampVerif_CCZNativeOriginalActiveLowerAverage
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderGoodEnsemble

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode Distillation CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- The fully retained original ideal parent is the same magic column
at each clear lower report. Only its carried joint reference is
restricted to that report. -/
theorem originalDecoderLiveMagicColumn_lowerMarginal
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) (η : P.Ext node member → ℂ) :
    let E := P.originalDecoderActiveLowerBasis node member
    let L := P.originalDecoderLowerBasis node member
    traceExtracted ((amplitudeDensity (originalDecoderLiveMagicColumn π k η)).submatrix E.symm E.symm) =
      ∑ l : SyndromeRetiredBank v, amplitudeDensity
        (originalDecoderLiveMagicColumn π k (fun r => η (L.symm (l,r)))) := by
  intro E L
  ext a b
  simp only [traceExtracted,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply,
    amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply]
  rfl

/-- Uniform retirement of all 84 original lower packet keys leaves
the same ideal parent column. The original ciphertext and clear
lower report labels are summed on their separate registers. -/
theorem originalDecoderLiveMagicColumn_lowerAverage {B : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) (η : P.Ext node member → ℂ)
    (H : Matrix B (RegisterBasis v 3 × P.Ext node member) ℂ) :
    let E := P.originalDecoderActiveLowerBasis node member
    let L := P.originalDecoderLowerBasis node member
    let U (q : Lower v) : Matrix (RegisterBasis v 3 × P.Ext node member) (RegisterBasis v 3 × P.Ext node member) ℂ :=
      (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ P.originalDecoderExternalLowerPad node member π q
    let H' (i : SyndromeRetiredBank v) : Matrix B (RegisterBasis v 3 × P.Rest node member) ℂ :=
      discardedResourceResidual (H.submatrix id E.symm) i
    (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ q : Lower v,
      (H*U q) * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H*U q)ᴴ =
      ∑ i : SyndromeRetiredBank v, ∑ l : SyndromeRetiredBank v, amplitudeDensity
        (H' i *ᵥ originalDecoderLiveMagicColumn π k (fun r => η (L.symm (l,r)))) := by
  intro E L U H'
  let σ := amplitudeDensity (originalDecoderLiveMagicColumn π k η)
  calc
    _ = ∑ i : SyndromeRetiredBank v, H' i * traceExtracted (σ.submatrix E.symm E.symm) * (H' i)ᴴ :=
      P.originalDecoderExternalLowerPad_average node member π H σ
    _ = _ := by
      have h := P.originalDecoderLiveMagicColumn_lowerMarginal node member π k η
      change traceExtracted (σ.submatrix E.symm E.symm) = _ at h
      dsimp only [L]
      rw [h]
      simp only [Matrix.mul_sum,Matrix.sum_mul,syndromeDecoderDensity_mulVec]

/-- The clear reference normalization is unchanged after summing all
original lower read labels. -/
theorem originalDecoderLowerReference_clearMass (η : P.Ext node member → ℂ) :
    let L := P.originalDecoderLowerBasis node member
    (∑ l : SyndromeRetiredBank v, nativePlainMass (fun r => η (L.symm (l,r)))) = nativePlainMass η := by
  intro L
  unfold nativePlainMass
  have h := L.symm.sum_comp (fun x => ‖η x‖^2)
  rw [Fintype.sum_prod_type] at h
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
