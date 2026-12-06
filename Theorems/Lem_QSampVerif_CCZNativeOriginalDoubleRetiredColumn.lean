import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeCompleteRetire

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5000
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

private theorem traceExtracted_reindex_pure_sum {A B C I : Type*} [Fintype A] [Fintype I]
    (L : C ≃ A × B) (X : I → C → ℂ) :
    traceExtracted ((∑ i, amplitudeDensity (X i)).submatrix L.symm L.symm) =
      ∑ i : I, ∑ a : A, amplitudeDensity (fun b => X i (L.symm (a,b))) := by
  ext a b
  simp only [traceExtracted,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply,
    amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply]
  exact Finset.sum_comm

private noncomputable def originalNodeInactiveClearColumn
    (decoded : Fin 11 → BellLabel) (ψ : P.Ret node member → ℂ) (i : Inactive v) :
    RegisterBasis v 3 × P.Ext node member → ℂ :=
  let E := originalDecoderActiveBasis v (P.Ext node member)
  let D : Matrix (P.Ret node member) (P.Ret node member) ℂ :=
    originalDecoderReceiverFrame (R := P.Ext node member) decoded
  fun x => (Dᴴ *ᵥ ψ) (E.symm (i,x))

/-- One pure retained column after tracing the original inactive and lower
words, preserving arbitrary joint amplitudes on the original parent and
all passive coordinates. -/
noncomputable def originalNodeDoubleRetiredClearColumn
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (ψ : P.OriginalDecoderRetainedBasis node member → ℂ) (i : Inactive v) (l : SyndromeRetiredBank v) :
    RegisterBasis v 3 × P.Rest node member → ℂ :=
  let L := P.originalDecoderActiveLowerBasis node member
  let V : Matrix (RegisterBasis v 3 × P.Ext node member) _ ℂ :=
    packetBankPadMatrix π k ⊗ₖ (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)
  fun x => (V *ᵥ P.originalNodeInactiveClearColumn node member decoded ψ i) (L.symm (l,x))

private theorem decoderRetiredClearColumn_on {w : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (I : Fintype (OriginalDecoderPadReference w R)) (b : Fin 11 → BellLabel)
    (ψ : OriginalDecoderPadReference w R → ℂ) (i : Inactive w) (x : RegisterBasis w 3 × R) :
    letI := I
    ((originalDecoderReceiverFrame b)ᴴ *ᵥ ψ) ((originalDecoderActiveBasis w R).symm (i,x)) =
      originalDecoderRetiredClearColumn b ψ i x := by
  have hI : I = instFintypeProd (OriginalDecoderOutsideData → Report w) (RegisterBasis w 11 × R) :=
    Subsingleton.elim _ _
  cases hI
  rfl

/-- The physical double retirement applies the final pad after the
same clear inverse frame on the original one-bank retirement chart. -/
theorem originalNodeDoubleRetiredClearColumn_eq_retired
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (ψ : P.Ret node member → ℂ) (i : Inactive v) (l : SyndromeRetiredBank v)
    (x : RegisterBasis v 3 × P.Rest node member) :
    let V : Matrix (RegisterBasis v 3 × P.Ext node member) _ ℂ :=
      packetBankPadMatrix π k ⊗ₖ (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)
    P.originalNodeDoubleRetiredClearColumn node member π decoded k ψ i l x =
      (V *ᵥ originalDecoderRetiredClearColumn decoded ψ i)
        ((P.originalDecoderActiveLowerBasis node member).symm (l,x)) := by
  intro V
  unfold originalNodeDoubleRetiredClearColumn
  congr 1
  funext a
  exact decoderRetiredClearColumn_on (P.originalDecoderRetainedBasis_fintype node member) decoded ψ i a

/-- In the exact original decoder density, tracing the two retired clear
packet banks gives the sum of these pure joint columns. -/
theorem originalNodeDoubleRetiredClearColumn_marginal
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (ψ : P.OriginalDecoderRetainedBasis node member → ℂ) :
    let L := P.originalDecoderActiveLowerBasis node member
    traceExtracted ((P.originalDecoderNativeActiveRow node member π decoded k ψ).submatrix L.symm L.symm) =
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        amplitudeDensity (P.originalNodeDoubleRetiredClearColumn node member π decoded k ψ i l) := by
  intro L
  let R := P.Ret node member
  let E := originalDecoderActiveBasis v (P.Ext node member)
  let D : Matrix R R ℂ := originalDecoderReceiverFrame (R := P.Ext node member) decoded
  let V : Matrix (RegisterBasis v 3 × P.Ext node member) _ ℂ :=
    packetBankPadMatrix π k ⊗ₖ (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)
  let C (i : Inactive v) := P.originalNodeInactiveClearColumn node member decoded ψ i
  let X (i : Inactive v) := V *ᵥ C i
  have hTrace : traceExtracted ((amplitudeDensity (Dᴴ *ᵥ ψ)).submatrix E.symm E.symm) =
      ∑ i, amplitudeDensity (C i) := by
    ext a b
    simp only [traceExtracted,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply,
      amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,C,originalNodeInactiveClearColumn]
    rfl
  have h : P.originalDecoderNativeActiveRow node member π decoded k ψ =
      ∑ i : Inactive v, amplitudeDensity (X i) := by
    change V * traceExtracted ((amplitudeDensity (Dᴴ *ᵥ ψ)).submatrix E.symm E.symm) * Vᴴ = _
    rw [hTrace,Matrix.mul_sum,Matrix.sum_mul]
    simp only [syndromeDecoderDensity_mulVec,X]
  rw [h]
  exact traceExtracted_reindex_pure_sum L X

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
