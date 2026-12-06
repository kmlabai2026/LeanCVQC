import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryParentBudget
import Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighReference

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

/-- Averaging the original surviving triple pad yields exactly the
clear parent weight times the common ciphertext reference, preserving
the same joint outside column. -/
theorem originalRetainedParentPad_weight {v : ℕ} {R : Type} {O : Type*}
    [DecidableEq R] [Fintype R] [Fintype O]
    (π : Equiv.Perm (Positions v)) (p : RegisterBasis v 3 → ℂ) (c : R → ℂ)
    (K : Matrix O (RegisterBasis v 3 × R) ℂ) :
    (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
      nativePlainMass (K *ᵥ (fun a => (packetBankPadMatrix π k *ᵥ p) a.1 * c a.2)) =
      nativePlainMass p * refMass (liveReference (RegisterBasis v 3) (amplitudeDensity c)) K := by
  let ψ (a : RegisterBasis v 3 × R) := p a.1 * c a.2
  let A (k : RegisterKeys v 3) := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
  have hVec (k : RegisterKeys v 3) : A k *ᵥ ψ =
      fun a => (packetBankPadMatrix π k *ᵥ p) a.1 * c a.2 := by
    funext a
    change ((packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) (a.1,a.2) = _
    rw [matrixTensorIdentity_mulVec]
    simp only [ψ,Matrix.mulVec,dotProduct,mul_assoc,Finset.sum_mul]
  have hEach (k : RegisterKeys v 3) :
      nativePlainMass (K *ᵥ (A k *ᵥ ψ)) = refMass (A k * amplitudeDensity ψ * (A k)ᴴ) K := by
    rw [← syndromeDecoderDensity_mulVec]
    exact (refMass_ket (A k *ᵥ ψ) K).symm
  simp only [← hVec,hEach,← refMass_sum,← refMass_realScale]
  simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
  have h := packetBankPadMatrix_indexed_average (I := Fin 3) π (amplitudeDensity ψ)
  change refMass ((Fintype.card (RegisterKeys v 3) : ℂ)⁻¹ • (∑ k : RegisterKeys v 3,
    A k * amplitudeDensity ψ * (A k)ᴴ)) K = _
  rw [h]
  have ht : traceExtracted (amplitudeDensity ψ) = (nativePlainMass p : ℂ) • amplitudeDensity c :=
    traceExtracted_tensorAmplitude p c
  rw [ht,liveReference,Matrix.kronecker_smul]
  rfl

end QSampVerif.TriorthogonalCCZ
