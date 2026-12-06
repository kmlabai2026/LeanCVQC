import Theorems.Lem_QSampVerif_CCZNativeOriginalFixedUseRecord
import Theorems.Lem_QSampVerif_CCZNativeOriginalActiveLowerAverage

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5300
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
private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v

@[instance_reducible] private noncomputable def activeFintype {v : ℕ} {R : Type*} [Fintype R] :
    Fintype (OriginalDecoderPadReference v R) := inferInstance

private theorem activeResidual_support {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] (I : Fintype (OriginalDecoderPadReference v R)) (Ω : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (r : OriginalDecoderInactiveSlot → Report v) :
    let E := originalDecoderActiveBasis v R
    let U : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω)
    letI := I
    G * U = G →
      discardedResourceResidual (G.submatrix id E.symm) r * ((1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ Ω) =
        discardedResourceResidual (G.submatrix id E.symm) r := by
  have hI : (activeFintype : Fintype (OriginalDecoderPadReference v R)) = I := Subsingleton.elim _ _
  rw [← hI]
  dsimp only
  intro h
  have hR := originalDecoderActiveResidual_rightReference Ω G r
  dsimp only at hR
  rw [h] at hR
  exact hR.symm

/-- The original fixed raw record on the remaining reference. -/
noncomputable def originalNodeRetiredFixedUseRecord
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v) :
    Matrix (P.Rest node member) (P.Rest node member) ℂ :=
  let D := P.originalNodeParentReferenceEquiv node member split tr
  Matrix.diagonal fun r => if (D r).1 = raw then 1 else 0

/-- The fixed report projector leaves the original lower words untouched. -/
theorem originalNodeDecoderFixedUseRecord_lower
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v) :
    let L := P.originalDecoderLowerBasis node member
    let Ω := P.originalNodeRetiredFixedUseRecord node member split tr raw
    P.originalNodeDecoderFixedUseRecord node member split tr raw =
      ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ Ω).submatrix L L := by
  intro L Ω
  let D := P.originalNodeParentReferenceEquiv node member split tr
  let f (r : P.Rest node member) := if (D r).1 = raw then (1 : ℂ) else 0
  change Matrix.diagonal (fun x => f (L x).2) =
    ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ Matrix.diagonal f).submatrix L L
  exact (identity_kronecker_diagonal_submatrix L f).symm

private theorem activeLower_reindex_fixedUseRecord
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v) :
    let E := P.originalDecoderActiveLowerBasis node member
    let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
    let Ω' := P.originalNodeRetiredFixedUseRecord node member split tr raw
    ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω).submatrix E.symm E.symm =
      (1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω') := by
  intro E Ω Ω'
  let L := P.originalDecoderLowerBasis node member
  rw [show Ω = ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ Ω').submatrix L L from
    P.originalNodeDecoderFixedUseRecord_lower node member split tr raw]
  ext a b
  have hA : E.symm a = (a.2.1,L.symm (a.1,a.2.2)) := rfl
  have hB : E.symm b = (b.2.1,L.symm (b.1,b.2.2)) := rfl
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,hA,hB,L.apply_symm_apply]
  ring

/-- Projecting out the two retired ciphertext packet banks preserves
the fixed original 140-use report on the common residual operator. -/
theorem originalNodeRetiredOuter_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
        P.originalNodeDecoderFixedUseRecord node member split tr raw)) = Q)
    (i : OriginalDecoderInactiveSlot → Report v) (l : SyndromeRetiredBank v) :
    let D := originalDecoderActiveBasis v (P.Ext node member)
    let E := P.originalDecoderActiveLowerBasis node member
    let H := discardedResourceResidual (Q.submatrix id D.symm) i
    let K := discardedResourceResidual (H.submatrix id E.symm) l
    K * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = K := by
  intro D E H K
  let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
  let Ω' := P.originalNodeRetiredFixedUseRecord node member split tr raw
  let V : Matrix (RegisterBasis v 3 × P.Ext node member) (RegisterBasis v 3 × P.Ext node member) ℂ :=
    (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω
  let V' : Matrix (RegisterBasis v 3 × P.Rest node member) (RegisterBasis v 3 × P.Rest node member) ℂ :=
    (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω'
  have hH : H * V = H :=
    activeResidual_support (P.originalDecoderRetainedBasis_fintype node member) Ω Q i hQ
  have hV : V.submatrix E.symm E.symm =
      (1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ V' :=
    P.activeLower_reindex_fixedUseRecord node member split tr raw
  let K' := H.submatrix id E.symm
  have hK : K' * ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ V') = K' := by
    rw [← hV]
    exact (Matrix.submatrix_mul_equiv H V id E.symm E.symm).trans
      (congrArg (fun M => M.submatrix id E.symm) hH)
  have h := discardedResourceResidual_rightReference K' l V'
  rw [hK] at h
  exact h.symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
