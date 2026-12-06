import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedKets

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Basis (I S : Type*) := (I → Bool) × S

/-- Apply the original selected-resource endpoint to clear inputs
that already include the terminal character gauge. The same discarded
clear row is used on both arms, independently of the ciphertext row. -/
def mbqcOriginalTerminalSelectedGauged {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (P : Matrix (Basis A S) (Basis A S) ℂ)
    (G H : (Drop e → Bool) → Matrix O (Basis A S) ℂ)
    (ψ φ : Basis I S → ℂ) : Matrix O O ℂ :=
  let _ : Fintype (Drop e) := Fintype.ofFinite _
  let _ : DecidableEq (Drop e) := Classical.decEq _
  let E := mbqcOriginalTerminalSelectionBasis e S
  ∑ z : Drop e → Bool, ∑ a : Drop e → Bool,
    Matrix.vecMulVec (G z *ᵥ (P *ᵥ fun x => ψ (E.symm (a,x))))
      (star (H z *ᵥ (P *ᵥ fun x => φ (E.symm (a,x)))))

/-- The gauged endpoint is exactly the original selected terminal
map, with rectangular ciphertext operators unchanged. -/
theorem mbqcOriginalTerminalSelectedCoherentAt_gauged {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (G H : Matrix O (Basis I S) ℂ) (ψ φ : Basis I S → ℂ) (f g : I → MBQCOriginalKeyCharacter) :
    mbqcOriginalTerminalSelectedCoherentAt e τ p aux G H ψ φ f g =
      mbqcOriginalTerminalSelectedGauged e (mbqcOriginalTerminalBankPauli p aux)
        (mbqcOriginalTerminalSelectedOperator e τ G f) (mbqcOriginalTerminalSelectedOperator e τ H g)
        (mbqcOriginalTerminalCharacterGauge (S := S) f *ᵥ ψ) (mbqcOriginalTerminalCharacterGauge (S := S) g *ᵥ φ) :=
  by
    unfold mbqcOriginalTerminalSelectedGauged
    exact mbqcOriginalTerminalSelectedCoherentAt_kets e τ p aux G H ψ φ f g

@[simp]
theorem mbqcOriginalTerminalSelectedGauged_zero_left {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (P : Matrix (Basis A S) (Basis A S) ℂ)
    (G H : (Drop e → Bool) → Matrix O (Basis A S) ℂ) (φ : Basis I S → ℂ) :
    mbqcOriginalTerminalSelectedGauged e P G H 0 φ = 0 := by
  simp only [mbqcOriginalTerminalSelectedGauged,Pi.zero_apply,show (fun _ : Basis A S => (0 : ℂ)) = 0 from rfl,
    Matrix.mulVec_zero,Matrix.zero_vecMulVec,Finset.sum_const_zero]

@[simp]
theorem mbqcOriginalTerminalSelectedGauged_zero_right {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (P : Matrix (Basis A S) (Basis A S) ℂ)
    (G H : (Drop e → Bool) → Matrix O (Basis A S) ℂ) (ψ : Basis I S → ℂ) :
    mbqcOriginalTerminalSelectedGauged e P G H ψ 0 = 0 := by
  simp only [mbqcOriginalTerminalSelectedGauged,Pi.zero_apply,show (fun _ : Basis A S => (0 : ℂ)) = 0 from rfl,
    Matrix.mulVec_zero,star_zero,Matrix.vecMulVec_zero,Finset.sum_const_zero]

end

end QSampVerif
