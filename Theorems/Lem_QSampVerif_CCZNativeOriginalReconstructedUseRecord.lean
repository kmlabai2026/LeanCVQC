import Theorems.Lem_QSampVerif_CCZNativeOriginalFixedUseRetirement
import Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedActiveDensity

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member

@[instance_reducible] private noncomputable def retainedFintype {v : ℕ} {R : Type*} [Fintype R] :
    Fintype (OriginalDecoderPadReference v R) := inferInstance

private theorem reconstructed_mul_fixed {v : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (I : Fintype (OriginalDecoderPadReference v R))
    (p : OriginalDecoderOutsideData → Pad (Positions v)) (Ω : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    let U : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω)
    let T := originalDecoderRetainedPauli (Ref := R) p
    letI := I
    G * U = G → (G*T)*U = G*T := by
  cases Subsingleton.elim I (retainedFintype : Fintype (OriginalDecoderPadReference v R))
  dsimp only
  intro hG
  have hTU := originalDecoderRetainedPauli_commuteExternal p Ω
  dsimp only at hTU
  rw [Matrix.mul_assoc,hTU,← Matrix.mul_assoc,hG]

/-- Absorbing the one-bad decoder correction leaves the original
literal use-report support unchanged before either retirement. -/
theorem originalNodeReconstructedCiphertext_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (Q : Matrix (Qubits n) (P.Ret node member) ℂ) :
    let D := P.originalNodeDecoderFixedUseRecord node member split tr raw
    let U := (1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ D)
    let T := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    Q * U = Q → (Q*T)*U = Q*T :=
  reconstructed_mul_fixed (P.originalDecoderRetainedBasis_fintype node member)
    (originalDecoderReconstructedOutsidePauli bad syn) _ Q

/-- Absorbing the exact one-bad outside decoder Pauli leaves the same
fixed original use report on the residual after both retirements. -/
theorem originalNodeReconstructedRetiredOuter_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
        P.originalNodeDecoderFixedUseRecord node member split tr raw)) = Q)
    (i : OriginalDecoderInactiveSlot → Report v) (l : SyndromeRetiredBank v) :
    let D := originalDecoderActiveBasis v (P.Ext node member)
    let E := P.originalDecoderActiveLowerBasis node member
    let T := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let H := discardedResourceResidual ((Q*T).submatrix id D.symm) i
    let K := discardedResourceResidual (H.submatrix id E.symm) l
    K * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = K := by
  intro D E T H K
  let M : Matrix (Qubits n) (P.Ret node member) ℂ := Q*T
  have hM := reconstructed_mul_fixed (P.originalDecoderRetainedBasis_fintype node member)
    (originalDecoderReconstructedOutsidePauli bad syn)
    (P.originalNodeDecoderFixedUseRecord node member split tr raw) Q hQ
  exact P.originalNodeRetiredOuter_fixedUseRecord node member split tr raw M hM i l

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
