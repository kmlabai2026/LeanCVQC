import Theorems.Lem_QSampVerif_CCZNativeOriginalFuturePadAverage
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeFullReference

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem fullNodeBankBasis_reference_eq (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (Ω : Matrix (AmbientPacketReference (P.fullBankPlace node member))
      (AmbientPacketReference (P.fullBankPlace node member)) ℂ) :
    (liveReference (NativeNodeFullBank → Report v) Ω).submatrix (P.fullNodeBankBasis node member)
        (P.fullNodeBankBasis node member) =
      (liveReference (RegisterBasis v (Fintype.card NativeNodeFullBank)) Ω).submatrix
        (ambientPacketBasis (P.fullBankPlace node member)) (ambientPacketBasis (P.fullBankPlace node member)) := by
  let E := (Fintype.equivFin NativeNodeFullBank).symm.arrowCongr (Equiv.refl (Report v))
  let A := ambientPacketBasis (P.fullBankPlace node member)
  have hBasis : P.fullNodeBankBasis node member = A.trans (E.prodCongr (Equiv.refl _)) := rfl
  rw [hBasis]
  ext a b
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    Equiv.apply_eq_iff_eq,Fintype.card_congr E]
  rfl

/-- The complete original frontier reference is exactly the normalized
reference used at its next original encoder. All future live packets
and the remaining exterior occupy their actual physical coordinates. -/
theorem originalCCZFrontierReference_cut (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    let A := originalCCZFrontierPackets member done (node :: future)
    let J := originalCCZOutsidePackets member done future node
    let all := P.originalCCZPacketPlace A
    let outside := P.originalCCZPacketPlace J
    ∀ Ω : Matrix (AmbientPacketReference all) (AmbientPacketReference all) ℂ,
      let E := originalCCZOutsideReferenceChart (P.fullBankPlace node member) outside all
      let X := (liveReference (RegisterBasis v (Fintype.card J)) Ω).submatrix E E
      (liveReference (NativeNodeFullBank → Report v) X).submatrix
        (P.fullNodeBankBasis node member) (P.fullNodeBankBasis node member) =
      (liveReference (RegisterBasis v (Fintype.card A)) Ω).submatrix
        (ambientPacketBasis all) (ambientPacketBasis all) := by
  intro A J all outside Ω E X
  obtain ⟨hUnion,hSeparate⟩ := P.originalCCZFrontierWireChart_cut member hOrder
  have hOut : Set.range outside = P.originalCCZPacketWires J := P.originalCCZPacketPlace_range J
  have hGood : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range outside) := by
    rw [hOut]
    exact hSeparate.symm
  have hChart : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range outside := by
    rw [hOut]
    exact hUnion
  rw [P.fullNodeBankBasis_reference_eq node member X]
  exact originalCCZPlacedLiveReference_split (P.fullBankPlace node member) outside all hGood hChart Ω

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
