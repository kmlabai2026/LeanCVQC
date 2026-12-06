import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActivePads
import Theorems.Lem_QSampVerif_NativeMBQCDiscardedResource

set_option autoImplicit false
set_option maxHeartbeats 875000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms CCZInjection
open scoped Classical Matrix Kronecker

/-- Selecting an outer retired basis row commutes with any operator
on the untouched factor. -/
theorem discardedResourceResidual_rightReference {A R B : Type*}
    [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (G : Matrix B (A × R) ℂ) (a : A) (Ω : Matrix R R ℂ) :
    discardedResourceResidual (G * ((1 : Matrix A A ℂ) ⊗ₖ Ω)) a =
      discardedResourceResidual G a * Ω := by
  let I : Matrix (A × R) R ℂ := discardedBasisInclusion a
  let V := (1 : Matrix A A ℂ) ⊗ₖ Ω
  have hI : V * I = I * Ω := by
    ext ⟨b,r⟩ s
    calc
      _ = V (b,r) (a,s) := by
        rw [Matrix.mul_apply,Finset.sum_eq_single (a,s)]
        · simp [I,discardedBasisInclusion]
        · intro x _ hx
          have hx' : ¬ (x.1 = a ∧ x.2 = s) := fun h => hx (Prod.ext h.1 h.2)
          simp only [I,discardedBasisInclusion,Matrix.of_apply,if_neg hx',mul_zero]
        · simp
      _ = _ := by
        rw [Matrix.mul_apply,Finset.sum_eq_single r]
        · by_cases h : b = a <;> simp [V,I,discardedBasisInclusion,h]
        · intro t _ ht
          simp [I,discardedBasisInclusion,Ne.symm ht]
        · simp
  unfold discardedResourceResidual
  change _ • ((G * V) * I) = (_ • (G * I)) * Ω
  rw [Matrix.mul_assoc G V,hI,← Matrix.mul_assoc G I,Matrix.smul_mul]

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

/-- A carried outside operator remains on the same physical external
coordinates after the original inactive decoder report is selected. -/
theorem originalDecoderActiveResidual_rightReference {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] (Ω : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ)
    (r : OriginalDecoderInactiveSlot → Report v) :
    let E := originalDecoderActiveBasis v R
    let U : Matrix (OriginalDecoderPadReference v R) _ ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
    discardedResourceResidual ((G*U).submatrix id E.symm) r =
      discardedResourceResidual (G.submatrix id E.symm) r *
        ((1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ Ω) := by
  intro E U
  have hU := originalDecoderActiveBasis_externalReference v Ω
  dsimp only at hU
  have hMul : (G * U).submatrix id E.symm = (G.submatrix id E.symm) * (U.submatrix E.symm E.symm) :=
    (Matrix.submatrix_mul_equiv G U id E.symm E.symm).symm
  rw [hMul,hU]
  exact discardedResourceResidual_rightReference (G.submatrix id E.symm) r _

end QSampVerif.TriorthogonalCCZ
