import Theorems.Lem_QSampVerif_CCZNativeOriginalFixedUseRetirement
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeUseReference

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Parent := RegisterBasis v 3 × P.Passive node member

/-- Keep the original retained parent packets online while removing
the consumed use report directions from the carried reference. -/
noncomputable def originalNodeRetiredParentChart
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    (RegisterBasis v 3 × P.Rest node member) ≃ P.Parent node member × Raw v :=
  let E := P.originalNodeParentReferenceEquiv node member split tr
  ⟨fun x => ((x.1,(E x.2).2),(E x.2).1),
   fun x => (x.1.1,E.symm (x.2,x.1.2)),
   fun _ => by simp only [Prod.eta,Equiv.symm_apply_apply],
   fun _ => by simp only [Prod.eta,Equiv.apply_symm_apply]⟩

/-- Restrict the original residual to the literal complete use record.
The live parent words and all passive qubits retain their positions. -/
noncomputable def originalNodeRetiredParentOperator {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.Rest node member) ℂ) :
    Matrix (Qubits n) (P.Parent node member) ℂ :=
  let E := P.originalNodeRetiredParentChart node member split tr
  H.submatrix id (fun a => E.symm (a,raw))

private theorem originalNodeRetiredParent_projector
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let V := P.originalNodeRetiredFixedUseRecord node member split tr raw
    (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ V =
      Matrix.diagonal (fun x => if (E x).2 = raw then 1 else 0) := by
  intro E V
  let D := P.originalNodeParentReferenceEquiv node member split tr
  ext a b
  change ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
    Matrix.diagonal (fun r : P.Rest node member => if (D r).1 = raw then 1 else 0)) a b =
      Matrix.diagonal (fun x => if (E x).2 = raw then 1 else 0) a b
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.diagonal_apply,Prod.ext_iff]
  have hEntry (x : RegisterBasis v 3 × P.Rest node member) : (E x).2 = (D x.2).1 := rfl
  by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.2 = b.2 <;>
    simp only [hEntry,h₁,h₂,if_true,if_false,true_and,false_and,one_mul,zero_mul,mul_zero]

private theorem originalNodeRetiredParentOperator_expand {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.Rest node member) ℂ)
    (hH : H * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = H) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let K := P.originalNodeRetiredParentOperator node member split tr raw H
    H = (Matrix.of fun (b : Qubits n) (a : P.Parent node member × Raw v) =>
      if a.2 = raw then K b a.1 else 0).submatrix id E := by
  intro E K
  have hD := P.originalNodeRetiredParent_projector node member split tr raw
  dsimp only at hD
  rw [hD] at hH
  ext a x
  let entry (M : Matrix (Qubits n) (RegisterBasis v 3 × P.Rest node member) ℂ) := M a x
  let f (z : RegisterBasis v 3 × P.Rest node member) := if (E z).2 = raw then (1 : ℂ) else 0
  have hEntry : (H * Matrix.diagonal f) a x = H a x := congrArg entry hH
  have hx : H a x * (if (E x).2 = raw then 1 else 0) = H a x := by
    rw [Matrix.mul_diagonal] at hEntry
    exact hEntry
  change H a x = if (E x).2 = raw then H a (E.symm ((E x).1,raw)) else 0
  by_cases h : (E x).2 = raw
  · have hy : ((E x).1,raw) = E x := Prod.ext rfl h.symm
    rw [if_pos h,hy,E.symm_apply_apply]
  · rw [if_neg h]
    simpa only [if_neg h,mul_zero] using hx.symm

/-- The original retained column can be passed directly to the next
node after restricting its amplitude to the actual complete use report. -/
theorem originalNodeRetiredParentOperator_restrict {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.Rest node member) ℂ)
    (hH : H * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = H)
    (ψ : RegisterBasis v 3 × P.Rest node member → ℂ) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let K := P.originalNodeRetiredParentOperator node member split tr raw H
    H *ᵥ ψ = K *ᵥ (fun x => ψ (E.symm (x,raw))) := by
  intro E K
  have h := P.originalNodeRetiredParentOperator_expand node member split tr raw H hH
  dsimp only at h
  let L : Matrix (Qubits n) (P.Parent node member × Raw v) ℂ :=
    Matrix.of fun a x => if x.2 = raw then K a x.1 else 0
  have hH' : H = L.submatrix id E := h
  calc
    _ = L *ᵥ (ψ ∘ E.symm) := by
      funext a
      let f (x : P.Parent node member × Raw v) := L a x * ψ (E.symm x)
      change (∑ x, H a x * ψ x) = ∑ x, f x
      rw [hH']
      simpa only [f,Equiv.symm_apply_apply,Matrix.submatrix_apply,id_eq] using E.sum_comp f
    _ = _ := by
      funext a
      change (∑ x : P.Parent node member × Raw v, (if x.2 = raw then K a x.1 else 0) * ψ (E.symm x)) =
        ∑ x, K a x * ψ (E.symm (x,raw))
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The original fixed report disappears from the clean parent column
when its passive amplitude already lives on the carried chart. -/
theorem originalNodeRetiredParentOperator_mulVec {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.Rest node member) ℂ)
    (hH : H * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = H)
    (ψ : P.Parent node member → ℂ) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let K := P.originalNodeRetiredParentOperator node member split tr raw H
    H *ᵥ (fun x => ψ (E x).1) = K *ᵥ ψ := by
  intro E K
  have h := P.originalNodeRetiredParentOperator_restrict node member split tr raw H hH (fun x => ψ (E x).1)
  dsimp only at h
  simpa only [E,Equiv.apply_symm_apply] using h

/-- The remaining original joint ciphertext budget is preserved after
restricting to the actual complete use record. -/
theorem originalNodeRetiredParentOperator_reference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.Rest node member) ℂ)
    (hH : H * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = H)
    (Ω : Matrix (P.Parent node member) (P.Parent node member) ℂ) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let K := P.originalNodeRetiredParentOperator node member split tr raw H
    let R : Matrix (P.Parent node member × Raw v) (P.Parent node member × Raw v) ℂ :=
      Ω ⊗ₖ Matrix.of (fun a b => if a = raw ∧ b = raw then (1 : ℂ) else 0)
    refMass (R.submatrix E E) H = refMass Ω K := by
  intro E K R
  have h := P.originalNodeRetiredParentOperator_expand node member split tr raw H hH
  dsimp only at h
  let L : Matrix (Qubits n) (P.Parent node member × Raw v) ℂ :=
    Matrix.of fun a x => if x.2 = raw then K a x.1 else 0
  have hH' : H = L.submatrix id E := h
  unfold refMass
  rw [hH',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,fixedReportLift_mul raw K Ω]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
