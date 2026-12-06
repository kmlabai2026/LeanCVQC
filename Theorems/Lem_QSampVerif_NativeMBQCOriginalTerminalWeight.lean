import Theorems.Lem_QSampVerif_NativeMBQCOriginalDiscardedPad
import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev Bits (I : Type*) := I → Bool
private abbrev Keys (I : Type*) := I → ZMod 2 × ZMod 2

/-- The exact terminal Pauli average of a product with a carried spectator. -/
theorem mbqcTerminalRowPad_product_twirl {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (u : Bits I → ℂ) (η : S → ℂ) :
    let ψ (z : Bits I × S) := u z.1 * η z.2
    (Fintype.card (Keys I) : ℂ)⁻¹ • (∑ k : Keys I,
      let P := mbqcTerminalRowPad k ⊗ₖ (1 : Matrix S S ℂ)
      P * amplitudeDensity ψ * Pᴴ) =
    (bornWeight u : ℂ) • nativeMeasuredUniformReference (A := Bits I) (amplitudeDensity η) := by
  intro ψ
  rw [mbqcTerminalRowPad_average]
  have hSum (x y : S) : (∑ z : Bits I, amplitudeDensity ψ (z,x) (z,y)) =
      (bornWeight u : ℂ) * amplitudeDensity η x y := by
    unfold amplitudeDensity
    simp only [Matrix.vecMulVec_apply,Pi.star_apply,ψ,star_mul]
    calc
      _ = ∑ z : Bits I, (u z * star (u z)) * (η x * star (η y)) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by
        rw [← Finset.sum_mul]
        simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,bornWeight]
  ext a b
  simp only [Matrix.of_apply,nativeMeasuredUniformReference,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,
    Matrix.one_apply,hSum]
  by_cases h : a.1 = b.1
  · simp only [if_pos h,mul_one]
    ring
  · simp only [if_neg h,mul_zero,zero_mul]

/-- Averaging the actual terminal binary pad under a fixed original
ciphertext coefficient gives the same maximally mixed reference mass
for every normalized pure clear branch, also with an arbitrary
carried spectator vector. -/
theorem mbqcTerminalRowPad_product_weight {I S O : Type*} [Fintype I] [Fintype S] [DecidableEq S] [Fintype O]
    (u : Bits I → ℂ) (η : S → ℂ) (K : Matrix O (Bits I × S) ℂ) :
    let ψ (z : Bits I × S) := u z.1 * η z.2
    ((Fintype.card (Keys I) : ℝ)⁻¹) * (∑ k : Keys I,
      let P := mbqcTerminalRowPad k ⊗ₖ (1 : Matrix S S ℂ)
      bornWeight (K *ᵥ (P *ᵥ ψ))) =
      bornWeight u * refMass (nativeMeasuredUniformReference (A := Bits I) (amplitudeDensity η)) K := by
  intro ψ
  have hTwirl := mbqcTerminalRowPad_product_twirl u η
  have h := congrArg (fun ρ : Matrix (Bits I × S) (Bits I × S) ℂ => refMass ρ K) hTwirl
  have hCast : (Fintype.card (Keys I) : ℂ)⁻¹ = (((Fintype.card (Keys I) : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [hCast,refMass_realScale,refMass_sum,refMass_realScale] at h
  have hTerm (k : Keys I) :
      let P := mbqcTerminalRowPad k ⊗ₖ (1 : Matrix S S ℂ)
      refMass (P * amplitudeDensity ψ * Pᴴ) K = bornWeight (K *ᵥ (P *ᵥ ψ)) := by
    intro P
    change refMass (physicalConjugation P (Matrix.vecMulVec ψ (star ψ))) K = _
    rw [physicalConjugation_dyad,refMass_ket]
    rfl
  calc
    _ = ((Fintype.card (Keys I) : ℝ)⁻¹) * (∑ k : Keys I,
        let P := mbqcTerminalRowPad k ⊗ₖ (1 : Matrix S S ℂ)
        refMass (P * amplitudeDensity ψ * Pᴴ) K) := by
      apply congrArg (((Fintype.card (Keys I) : ℝ)⁻¹) * ·)
      apply Finset.sum_congr rfl
      intro k _
      exact (hTerm k).symm
    _ = _ := h

end

end QSampVerif
