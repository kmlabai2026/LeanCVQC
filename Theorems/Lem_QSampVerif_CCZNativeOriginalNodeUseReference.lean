import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeCompressedOperator
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeReference

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev Raw (v : ℕ) := Fin 14 → CCZGlobalPreparationLayout.UseBankReports v

/-- Fixing an already recorded basis label and placing its corresponding
diagonal factor preserves the exact carried reference density. -/
theorem fixedReportLift_mul {L A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (b : R) (G : Matrix L A ℂ) (Ω : Matrix A A ℂ) :
    let K : Matrix L (A × R) ℂ := Matrix.of fun x y => if y.2 = b then G x y.1 else 0
    let ρ : Matrix (A × R) (A × R) ℂ :=
      Ω ⊗ₖ Matrix.of fun p q => if p = b ∧ q = b then (1 : ℂ) else 0
    K * ρ * Kᴴ = G * Ω * Gᴴ := by
  intro K ρ
  have h (x : L) (y : A × R) : (K*ρ) x y = if y.2=b then (G*Ω) x y.1 else 0 := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,K,ρ,Matrix.of_apply,Matrix.kroneckerMap_apply]
    by_cases hy : y.2 = b
    · simp only [hy,and_true,if_true]
      apply Finset.sum_congr rfl
      intro a _
      simp only [ite_mul,mul_ite,zero_mul,mul_zero,mul_one,
        ← ite_and, and_self,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    · simp only [hy,and_false,if_false,mul_zero,Finset.sum_const_zero]
  ext x y
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,h]
  apply Finset.sum_congr rfl
  intro a _
  simp only [K,Matrix.of_apply,apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
    ← ite_and,and_self,Finset.sum_ite_eq',Finset.mem_univ,if_true]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Terminal (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseLayerRegister v split tr (14*10) (P.OriginalNodeLoadedReference node member)

/-- Inserting the fixed original raw record to enter the physical
syndrome chart has exactly unit reference cost. The carried reference
matrix remains arbitrary and correlated with the live and lower bank. -/
theorem originalNodeUseTerminalOuter_reference {n : ℕ}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (records : Raw v)
    (G : Matrix (Qubits n) (P.Terminal node member split tr) ℂ)
    (Ω : Matrix (P.Terminal node member split tr) (P.Terminal node member split tr) ℂ) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let ρ : Matrix (P.Terminal node member split tr × Raw v) (P.Terminal node member split tr × Raw v) ℂ :=
      Ω ⊗ₖ Matrix.of fun a b => if a = records ∧ b = records then (1 : ℂ) else 0
    refMass (ρ.submatrix E E) (P.originalNodeUseTerminalOuter node member split tr records G) = refMass Ω G := by
  intro E ρ
  let K : Matrix (Qubits n) (P.Terminal node member split tr × Raw v) ℂ :=
    Matrix.of fun x y => if y.2 = records then G x y.1 else 0
  have hK : P.originalNodeUseTerminalOuter node member split tr records G = K.submatrix id E := rfl
  unfold refMass
  rw [hK,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]
  rw [fixedReportLift_mul records G Ω]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
