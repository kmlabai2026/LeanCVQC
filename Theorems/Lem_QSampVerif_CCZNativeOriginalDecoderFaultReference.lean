import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderUniformPullback
import Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedActiveDensity

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v

/-- The reconstructed original outside decoder Pauli acts unitarily on
its original still-live data registers. -/
theorem originalDecoderRetainedPauli_mul_adjoint {v : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (p : OriginalDecoderOutsideData → Pad (Positions v)) :
    let T := originalDecoderRetainedPauli (Ref := R) p
    T * Tᴴ = 1 := by
  intro T
  let A := originalDecoderRetainedReportEquiv v R
  let key : OriginalDecoderOutsidePads v := (p,fun _ => ⟨0,0⟩)
  let U := packetBankPadMatrix (Equiv.refl _) (originalDecoderRetainedKeyEquiv v key)
  have hT : T = (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A :=
    originalDecoderRetainedPad_packetBank (Equiv.refl _) key 1
  have hU : U * Uᴴ = 1 := packetBankPadMatrix_mul_conjTranspose _ _
  rw [hT,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hU,Matrix.mul_one,Matrix.one_kronecker_one]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

/-- Absorbing the reconstructed outside Pauli in the ciphertext
operator preserves the uniformly mixed original decoder reference. -/
theorem originalDecoderRetainedPauli_uniformReference {v : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (p : OriginalDecoderOutsideData → Pad (Positions v)) (Ω : Matrix R R ℂ) :
    let T := originalDecoderRetainedPauli (Ref := R) p
    let U := liveReference (Old v) (liveReference (RegisterBasis v 11) Ω)
    T * U * Tᴴ = U := by
  intro T U
  let V : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
    (1 : Matrix (Old v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
  let c : ℂ := (Fintype.card (RegisterBasis v 11) : ℂ)⁻¹ * (Fintype.card (Old v) : ℂ)⁻¹
  have hU : U = c • V := by
    simp only [U,liveReference,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,V,c]
  have hComm : T * V = V * T := originalDecoderRetainedPauli_commuteExternal p Ω
  have hT : T * Tᴴ = 1 := originalDecoderRetainedPauli_mul_adjoint (R := R) p
  rw [hU,Matrix.mul_smul,Matrix.smul_mul,hComm,Matrix.mul_assoc,hT,Matrix.mul_one]

end QSampVerif.TriorthogonalCCZ
