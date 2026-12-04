import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualCleanInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeRetainedDensity

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Ext := P.OriginalDecoderExternalReference node member

private theorem sourceClearSyndromeData_mulRef {R : Type*} (v : ℕ)
    (f : R → ℂ) (D : Blocks Logical → R → ℂ) (a : RegisterBasis v 42) (r : R) :
    sourceClearSyndromeData v (fun j s => f s * D j s) a r =
      f r * sourceClearSyndromeData v D a r := by
  unfold sourceClearSyndromeData encodeRegister
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold encodeThree
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro g _
  split <;> ring

/-- A coherent syndrome coefficient on the original lower and other
external registers moves to the decoder's external input while both
original fresh H endpoints and their original keys stay in place. -/
theorem originalDecoderSyndromeFreshInput_coefficient
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (keys : DecoderPairKeys v)
    (bad : Fin 14) (R : CoordinateFrame v) (η c : P.Ext node member → ℂ)
    (a : RegisterBasis v 42) (r : P.Ref node member) :
    let ext (r' : P.Ref node member) := (P.originalDecoderFullInputBasis node member (0,r')).2.2.2
    let φ := originalDecoderSyndromeLogicalPhase (P.originalDecoderSyndromeFreshInput node member π keys η)
    let ψ := originalDecoderSyndromeLogicalPhase (P.originalDecoderSyndromeFreshInput node member π keys (fun t => c t * η t))
    c (ext r) * applyRegisterPads π k (syndromeLivePauli bad R (sourceClearSyndromeData v φ)) a r =
      applyRegisterPads π k (syndromeLivePauli bad R (sourceClearSyndromeData v ψ)) a r := by
  intro ext φ ψ
  have hψ : ψ = fun j s => c (ext s) * φ j s := by
    funext j s
    unfold ψ φ ext originalDecoderSyndromeFreshInput originalDecoderSyndromeLogicalPhase
    dsimp only
    ac_rfl
  have hD (x : RegisterBasis v 42) :
      sourceClearSyndromeData v ψ x r = c (ext r) * sourceClearSyndromeData v φ x r := by
    rw [hψ,sourceClearSyndromeData_mulRef]
  rw [registerPads_explicit,registerPads_explicit]
  unfold syndromeLivePauli
  simp only [hD]
  ac_rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
