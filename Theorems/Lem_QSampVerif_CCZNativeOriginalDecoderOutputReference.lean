import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOutputBasis
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeUseReference

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Raw (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Output := OriginalDecoderPadReference v (P.OriginalDecoderExternalReference node member)

/-- Reinsert both original consumed report banks into their actual wire
addresses. The retained output operator can act on the full native
prover, irrespective of the width of its private workspace. -/
noncomputable def originalNodeDecoderTerminalOuter {n : ℕ} (raw : Raw v)
    (G : Matrix (Qubits n) (P.Output node member) ℂ) : Matrix (Qubits n) (Qubits ambient) ℂ :=
  let E := P.originalNodeDecoderTerminalBasis node member
  Matrix.of fun x y => if (E y).2 = raw then G x (E y).1 else 0

theorem originalNodeDecoderTerminalOuter_mulVec {n : ℕ} (raw : Raw v)
    (G : Matrix (Qubits n) (P.Output node member) ℂ) (ξ : Qubits ambient → ℂ) :
    let E := P.originalNodeDecoderTerminalBasis node member
    P.originalNodeDecoderTerminalOuter node member raw G *ᵥ ξ =
      G *ᵥ fun x => ξ (E.symm (x,raw)) := by
  intro E
  funext x
  let f (y : Qubits ambient) := if (E y).2 = raw then G x (E y).1 * ξ y else 0
  change (∑ y, (if (E y).2 = raw then G x (E y).1 else 0) * ξ y) =
    ∑ a, G x a * ξ (E.symm (a,raw))
  simp only [ite_mul,zero_mul]
  change (∑ y, f y) = _
  rw [← E.symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [f,Equiv.apply_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- Reinstalling the same native original syndrome and Bell records at the
retained triple boundary preserves the exact arbitrarily correlated
reference budget of this decoder outcome. -/
theorem originalNodeDecoderTerminalOuter_reference {n : ℕ} (raw : Raw v)
    (G : Matrix (Qubits n) (P.Output node member) ℂ) (Ω : Matrix (P.Output node member) (P.Output node member) ℂ) :
    let E := P.originalNodeDecoderTerminalBasis node member
    let ρ : Matrix (P.Output node member × Raw v) (P.Output node member × Raw v) ℂ :=
      Ω ⊗ₖ Matrix.of fun a b => if a = raw ∧ b = raw then (1 : ℂ) else 0
    refMass (ρ.submatrix E E) (P.originalNodeDecoderTerminalOuter node member raw G) = refMass Ω G := by
  intro E ρ
  let K : Matrix (Qubits n) (P.Output node member × Raw v) ℂ :=
    Matrix.of fun x y => if y.2 = raw then G x y.1 else 0
  have hK : P.originalNodeDecoderTerminalOuter node member raw G = K.submatrix id E := rfl
  unfold refMass
  rw [hK,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,fixedReportLift_mul raw G Ω]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
