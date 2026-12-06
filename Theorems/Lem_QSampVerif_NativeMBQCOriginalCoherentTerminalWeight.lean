import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalCoherentFrame
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalWeight
import Theorems.Lem_QSampVerif_DistillationLiveReference

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev Bits (I : Type*) := I → Bool
private abbrev Pad (I : Type*) := I → ZMod 2 × ZMod 2

private theorem spectator_mulVec {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (A : Matrix S S ℂ) (u : I → ℂ) (η : S → ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ A) *ᵥ (fun z : I × S => u z.1 * η z.2) =
      fun z => u z.1 * (A *ᵥ η) z.2 := by
  funext ⟨i,s⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual final shared binary pad gives exactly the canonical
reference mass times the carried clear norm on any positive Fourier
branch. All live source characters leave that Born weight unchanged. -/
theorem mbqcOriginalTerminalCoherentFrame_meanWeight {I S O : Type*}
    [Fintype I] [Fintype S] [DecidableEq S] [Fintype O]
    (f : I → MBQCOriginalKeyCharacter) (τ : I → ZMod 4) (aux : Matrix S S ℂ)
    (G : Matrix O (Bits I × S) ℂ) (u : Bits I → ℂ) (η : S → ℂ) :
    let ψ (z : Bits I × S) := u z.1 * η z.2
    (Fintype.card (Pad I) : ℝ)⁻¹ * (∑ p : Pad I, bornWeight (mbqcOriginalTerminalCoherentFrame f τ p aux G ψ)) =
      bornWeight u * refMass (liveReference (Bits I) (amplitudeDensity (aux *ᵥ η))) G := by
  intro ψ
  simp only [mbqcOriginalTerminalCoherentFrame_bornWeight]
  let P (p : Pad I) := mbqcTerminalRowPad p ⊗ₖ (1 : Matrix S S ℂ)
  have hPad (p : Pad I) : mbqcOriginalTerminalBankPauli p aux =
      P p * ((1 : Matrix (Bits I) (Bits I) ℂ) ⊗ₖ aux) := by
    unfold P
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rfl
  have hAction (p : Pad I) : mbqcOriginalTerminalBankPauli p aux *ᵥ ψ =
      P p *ᵥ fun z => u z.1 * (aux *ᵥ η) z.2 := by
    rw [hPad,← Matrix.mulVec_mulVec,spectator_mulVec]
  simp only [hAction]
  let Ω := amplitudeDensity (aux *ᵥ η)
  have hRef : nativeMeasuredUniformReference (A := Bits I) Ω = liveReference (Bits I) Ω := by
    ext ⟨x,s⟩ ⟨y,t⟩
    by_cases h : x = y <;> simp only [nativeMeasuredUniformReference,liveReference,
      Matrix.kronecker_apply,Matrix.smul_apply,Matrix.one_apply,h,if_true,if_false]
  rw [← hRef]
  exact mbqcTerminalRowPad_product_weight u (aux *ᵥ η) G

end

end QSampVerif
