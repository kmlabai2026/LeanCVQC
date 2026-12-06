import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTerminalWeight
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalSelected

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 10300

namespace QSampVerif

open QAlgorithms NativeFixedTranscript Distillation
open scoped Matrix Classical

noncomputable section

private abbrev Pad (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev Basis (I S : Type*) := (I → Bool) × S

private theorem traceDyad_bornWeight {O : Type*} [Fintype O] (u : O → ℂ) :
    (Matrix.vecMulVec u (star u)).trace.re = bornWeight u := by
  simp only [Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- Conditional on a fixed original ciphertext history and public
terminal correction, the actual selected terminal density has trace
exactly equal to the clear incoming mass times the common reference.
The discarded original pads, ciphertext and clear rows are all included. -/
theorem mbqcOriginalTerminalSelectedCoherentAt_meanTrace {A I S O : Type*}
    [Fintype A] [Fintype I] [dI : DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O]
    (e : A ↪ I) (τ : I → ZMod 4) (aux : Matrix S S ℂ) (G : Matrix O (Basis I S) ℂ)
    (f : I → MBQCOriginalKeyCharacter) (u : (I → Bool) → ℂ) (η : S → ℂ) :
    let ψ (x : Basis I S) := u x.1 * η x.2
    (Fintype.card (Pad A) : ℝ)⁻¹ * (∑ p : Pad A,
      (mbqcOriginalTerminalSelectedCoherentAt e τ p aux G G ψ ψ f f).trace.re) =
      bornWeight u * refMass (liveReference (I → Bool) (amplitudeDensity (aux *ᵥ η))) G := by
  have hI : dI = Classical.decEq I := Subsingleton.elim _ _
  subst dI
  intro ψ
  let trace (M : Matrix O O ℂ) := M.trace.re
  have hSelected := mbqcOriginalTerminalCoherentFrame_selectedAverage e τ aux G G ψ ψ f f
  have he := congrArg trace hSelected
  unfold trace at he
  simp only [Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul,Complex.re_sum,Complex.mul_re,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    traceDyad_bornWeight] at he
  exact he.symm.trans (mbqcOriginalTerminalCoherentFrame_meanWeight f τ aux G u η)

/-- All strictly accepted original private records share the same
ciphertext reference multiplier at the selected terminal. The only
remaining conditional factor is the sum of their genuine clear weights. -/
theorem mbqcOriginalTerminalSelectedRecords_meanTrace {A I S O D : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O] [Fintype D]
    (e : A ↪ I) (τ : I → ZMod 4) (aux : Matrix S S ℂ) (G : Matrix O (Basis I S) ℂ)
    (f : I → MBQCOriginalKeyCharacter) (u : D → (I → Bool) → ℂ) (η : S → ℂ) :
    let ψ (d : D) (x : Basis I S) := u d x.1 * η x.2
    (∑ d : D, (Fintype.card (Pad A) : ℝ)⁻¹ * ∑ p : Pad A,
      (mbqcOriginalTerminalSelectedCoherentAt e τ p aux G G (ψ d) (ψ d) f f).trace.re) =
      (∑ d : D, bornWeight (u d)) * refMass (liveReference (I → Bool) (amplitudeDensity (aux *ᵥ η))) G := by
  intro ψ
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  exact mbqcOriginalTerminalSelectedCoherentAt_meanTrace e τ aux G f (u d) η

end

end QSampVerif
