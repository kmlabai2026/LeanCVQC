import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedReference

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

noncomputable section

private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Basis (I S : Type*) := (I → Bool) × S

/-- The original selected clear branch on a fixed discarded plaintext
record. The original retained rows and external spectator are unchanged. -/
def mbqcOriginalTerminalSelectedClear {A I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (ψ : Basis I S → ℂ) (f : I → MBQCOriginalKeyCharacter)
    (z : Drop e → Bool) : Basis A S → ℂ :=
  fun a => (mbqcOriginalTerminalCharacterGauge (S := S) f *ᵥ ψ) ((mbqcOriginalTerminalSelectionBasis e S).symm (z,a))

private theorem selectedTrace_vecMulVec {A B : Type*} [Fintype A]
    (u v : A × B → ℂ) :
    mbqcOriginalSelectedTrace (Matrix.vecMulVec u (star v)) =
      ∑ a : A, Matrix.vecMulVec (fun b => u (a,b)) (star (fun b => v (a,b))) := by
  ext x y
  simp only [mbqcOriginalSelectedTrace,Matrix.of_apply,Matrix.vecMulVec_apply,Matrix.sum_apply,Pi.star_apply]

private theorem selected_dyad_action {A O : Type*} [Fintype A]
    (G H : Matrix O A ℂ) (P : Matrix A A ℂ) (u v : A → ℂ) :
    G * (P * Matrix.vecMulVec u (star v) * Pᴴ) * Hᴴ =
      Matrix.vecMulVec (G *ᵥ (P *ᵥ u)) (star (H *ᵥ (P *ᵥ v))) := by
  simp only [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- The precise original selected continuation carries two distinct
discarded records. The averaged ciphertext basis label determines its
shared rectangular operator, and the traced clear record determines
both sides' retained plaintext. Both records are summed coherently with
the same full physical original replies and surviving private pad. -/
theorem mbqcOriginalTerminalSelectedCoherentAt_kets {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (G H : Matrix O (Basis I S) ℂ) (ψ φ : Basis I S → ℂ) (f g : I → MBQCOriginalKeyCharacter) :
    let _ : Fintype (Drop e) := Fintype.ofFinite _
    let _ : DecidableEq (Drop e) := Classical.decEq _
    let P := mbqcOriginalTerminalBankPauli p aux
    let L := mbqcOriginalTerminalSelectedOperator e τ G f
    let R := mbqcOriginalTerminalSelectedOperator e τ H g
    mbqcOriginalTerminalSelectedCoherentAt e τ p aux G H ψ φ f g =
      ∑ z : Drop e → Bool, ∑ a : Drop e → Bool,
        Matrix.vecMulVec (L z *ᵥ (P *ᵥ mbqcOriginalTerminalSelectedClear e ψ f a))
          (star (R z *ᵥ (P *ᵥ mbqcOriginalTerminalSelectedClear e φ g a))) := by
  intro _ _ P L R
  let E := mbqcOriginalTerminalSelectionBasis e S
  let u := (mbqcOriginalTerminalCharacterGauge (S := S) f *ᵥ ψ) ∘ E.symm
  let v := (mbqcOriginalTerminalCharacterGauge (S := S) g *ᵥ φ) ∘ E.symm
  let ρ := mbqcOriginalSelectedTrace (Matrix.vecMulVec u (star v))
  change (∑ z : Drop e → Bool, L z * (P * ρ * Pᴴ) * (R z)ᴴ) = _
  rw [show ρ = _ from selectedTrace_vecMulVec u v]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact selected_dyad_action (L z) (R z) P _ _

end

end QSampVerif
