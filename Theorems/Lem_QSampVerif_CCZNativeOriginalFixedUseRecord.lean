import Theorems.Lem_QSampVerif_CCZNativeOriginalParentReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderExternalTransport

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
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellBasis (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11

/-- A diagonal reference projection pulls back through the original product chart. -/
theorem identity_kronecker_diagonal_submatrix {A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (E : C ≃ A × B) (f : B → ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ Matrix.diagonal f).submatrix E E =
      Matrix.diagonal (fun x => f (E x).2) := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.diagonal_apply]
  have h : (E x).1 = (E y).1 ∧ (E x).2 = (E y).2 ↔ x = y :=
    Prod.ext_iff.symm.trans E.injective.eq_iff
  by_cases h₁ : (E x).1 = (E y).1 <;> by_cases h₂ : (E x).2 = (E y).2 <;>
    simp only [← h,h₁,h₂,if_true,if_false,true_and,false_and,one_mul,zero_mul,mul_zero]

/-- The fixed original complete use report is represented by its exact
physical fibre in the still-live external decoder chart. -/
noncomputable def originalNodeDecoderFixedUseRecord
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v) :
    Matrix (P.Ext node member) (P.Ext node member) ℂ :=
  let E := P.originalNodeParentReferenceEquiv node member split tr
  let L := P.originalDecoderLowerBasis node member
  Matrix.diagonal fun x => if (E (L x).2).1 = raw then 1 else 0

theorem originalNodeDecoderFixedUseRecord_ambient
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let S := ambientPacketBasis (P.syndromePlace node member)
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
    ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
      (((1 : Matrix (BellBasis v) (BellBasis v) ℂ) ⊗ₖ Ω).submatrix J J)).submatrix S S =
      Matrix.diagonal (fun x => if (E x).2 = raw then 1 else 0) := by
  intro E S J Ω
  let L := P.originalDecoderLowerBasis node member
  let D := P.originalNodeParentReferenceEquiv node member split tr
  let f (z : P.Ext node member) := if (D (L z).2).1 = raw then (1 : ℂ) else 0
  change ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
    (((1 : Matrix (BellBasis v) (BellBasis v) ℂ) ⊗ₖ Matrix.diagonal f).submatrix J J)).submatrix S S = _
  rw [identity_kronecker_diagonal_submatrix,identity_kronecker_diagonal_submatrix]
  apply congrArg Matrix.diagonal
  funext x
  have h := congrArg Prod.fst (P.originalNodeParentReferenceEquiv_at node member split tr (S x).2)
  dsimp only at h
  rw [← P.originalNodeUseTerminalBasis_rawFiber node member split tr x] at h
  change (if (D (L (J (S x).2).2).2).1 = raw then (1 : ℂ) else 0) = _
  rw [h]

/-- Lifting the original 140-use terminal operator already fixes the
same actual raw report directions seen by the rest of the node. -/
theorem originalNodeUseTerminalOuter_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ) :
    let S := ambientPacketBasis (P.syndromePlace node member)
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
    let V := ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
      (((1 : Matrix (BellBasis v) (BellBasis v) ℂ) ⊗ₖ Ω).submatrix J J)).submatrix S S
    P.originalNodeUseTerminalOuter node member split tr raw G * V =
      P.originalNodeUseTerminalOuter node member split tr raw G := by
  intro S J Ω V
  rw [show V = Matrix.diagonal (fun x =>
    if (P.originalNodeUseTerminalBasis node member split tr x).2 = raw then (1 : ℂ) else 0) from
      P.originalNodeDecoderFixedUseRecord_ambient node member split tr raw]
  ext a x
  rw [Matrix.mul_diagonal]
  unfold originalNodeUseTerminalOuter
  simp only [Matrix.of_apply]
  split <;> simp_all only [mul_one,mul_zero]


/-- The same completed 140-use physical record remains fixed through
the actual original syndrome command and all eleven decoder replies. -/
theorem originalNodeCiphertextTail_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (s : Word v × Word v) (d : OriginalDecoderPauliTape v) :
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let G' := P.originalNodeUseTerminalOuter node member split tr raw G
    let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
    let U : Matrix (P.OriginalDecoderRetainedBasis node member) (P.OriginalDecoderRetainedBasis node member) ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω)
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G'*Sᴴ) (F.raw 141) s
    let Q := originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d ((B*K)*Wᴴ)
    Q * U = Q := by
  intro S G' Ω U W B K Q
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let A := ambientPacketBasis (P.syndromePlace node member)
  let V := ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
    (((1 : Matrix (BellBasis v) (BellBasis v) ℂ) ⊗ₖ Ω).submatrix J J)).submatrix A A
  have hV : G' * V = G' := P.originalNodeUseTerminalOuter_fixedUseRecord node member split tr raw G
  have h := P.originalNodeCiphertextTail_rightExternal node member Ω π cap F decoded s d G'
  dsimp only at h
  change originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d
      ((B * nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
        ((G'*V)*Sᴴ) (F.raw 141) s) * Wᴴ) = Q * U at h
  rw [hV] at h
  exact h.symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
