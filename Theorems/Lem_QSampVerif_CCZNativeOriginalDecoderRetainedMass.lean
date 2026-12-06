import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedAverage
import Theorems.Lem_QSampVerif_CCZNativeTerminalTwirlMass

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev Bank (v : ℕ) := OriginalDecoderRetainedPacket → Report v

/-- Averaging the actual retained decoder key book separates the squared
norm of the local clear state from its common ciphertext reference
mass. The reference keeps the complete passive amplitude. -/
theorem originalDecoderRetainedPad_referenceMass {v : ℕ} {R : Type} {B : Type*}
    [Fintype R] [DecidableEq R] [Fintype B]
    (π : Equiv.Perm (Positions v)) (u : Bank v → ℂ) (η : R → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    let E := originalDecoderRetainedReportEquiv v R
    let φ := (fun p : Bank v × R => u p.1 * η p.2) ∘ E
    let P (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
      (∑ o : OriginalDecoderOutsidePads v, nativePlainMass (G *ᵥ (P o *ᵥ φ))) =
      nativePlainMass u * refMass ((liveReference (Bank v) (amplitudeDensity η)).submatrix E E) G := by
  intro E φ P
  let ρ := amplitudeDensity φ
  let c := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  have hTerm (o : OriginalDecoderOutsidePads v) :
      nativePlainMass (G *ᵥ (P o *ᵥ φ)) = refMass (P o * ρ * (P o)ᴴ) G := by
    rw [Matrix.mulVec_mulVec]
    change (∑ b, ‖((G * P o) *ᵥ φ) b‖ ^ 2) = _
    rw [← refMass_ket]
    simp only [refMass,ρ,amplitudeDensity,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hAverage : (c : ℂ) • (∑ o : OriginalDecoderOutsidePads v, P o * ρ * (P o)ᴴ) =
      (liveReference (Bank v) (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E := by
    simpa only [c,Complex.ofReal_inv,Complex.ofReal_natCast] using originalDecoderRetainedPad_average π ρ
  have hPlain : ρ.submatrix E.symm E.symm = amplitudeDensity (fun p : Bank v × R => u p.1 * η p.2) := by
    ext a b
    simp only [ρ,φ,amplitudeDensity,Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Function.comp_apply,Equiv.apply_symm_apply]
  change c * (∑ o : OriginalDecoderOutsidePads v, nativePlainMass (G *ᵥ (P o *ᵥ φ))) = _
  simp only [hTerm,← refMass_sum,← refMass_realScale,hAverage,hPlain,traceExtracted_tensorAmplitude]
  have hScale : liveReference (Bank v) ((nativePlainMass u : ℂ) • amplitudeDensity η) =
      (nativePlainMass u : ℂ) • liveReference (Bank v) (amplitudeDensity η) := by
    simp only [liveReference,Matrix.kronecker_smul]
  rw [hScale]
  have hApply := congrFun (congrFun (Matrix.submatrix_smul (nativePlainMass u : ℂ)
    (liveReference (Bank v) (amplitudeDensity η))) E) E
  rw [hApply]
  rfl

end QSampVerif.TriorthogonalCCZ
