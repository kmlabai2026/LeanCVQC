import Theorems.Lem_QSampVerif_CCZNativeOriginalDoubleRetiredColumn
import Theorems.Lem_QSampVerif_CCZNativeOriginalRetiredParentFiber

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- A genuinely arbitrary original decoder row passes to pure
joint parent/reference components indexed by two clear retired words.
The independent ciphertext retirements change only the common operator. -/
theorem originalNodeArbitraryRetiredParent_density {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Fin 14 → UseBankReports v)
    (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
        P.originalNodeDecoderFixedUseRecord node member split tr raw)) = Q)
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (ψ : P.Ret node member → ℂ) :
    let D := originalDecoderActiveBasis v (P.Ext node member)
    let L := P.originalDecoderActiveLowerBasis node member
    let E := P.originalNodeRetiredParentChart node member split tr
    let V (i : Inactive v) := discardedResourceResidual (Q.submatrix id D.symm) i
    let H (i : Inactive v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((V i).submatrix id L.symm) l
    let K (i : Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeRetiredParentOperator node member split tr raw (H i l)
    let σ := P.originalDecoderNativeActiveRow node member π decoded k ψ
    let τ := traceExtracted (σ.submatrix L.symm L.symm)
    let φ (i : Inactive v) (l : SyndromeRetiredBank v) x :=
      P.originalNodeDoubleRetiredClearColumn node member π decoded k ψ i l (E.symm (x,raw))
    (∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, H i l * τ * (H i l)ᴴ) =
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v,
        amplitudeDensity (K i l *ᵥ φ j t) := by
  intro D L E V H K σ τ φ
  have hτ : τ = ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v,
      amplitudeDensity (P.originalNodeDoubleRetiredClearColumn node member π decoded k ψ j t) :=
    P.originalNodeDoubleRetiredClearColumn_marginal node member π decoded k ψ
  rw [hτ]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [← syndromeDecoderDensity_mulVec]
  exact congrArg amplitudeDensity (P.originalNodeRetiredParentOperator_restrict node member split tr raw
    (H i l) (P.originalNodeRetiredOuter_fixedUseRecord node member split tr raw Q hQ i l)
    (P.originalNodeDoubleRetiredClearColumn node member π decoded k ψ j t))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
