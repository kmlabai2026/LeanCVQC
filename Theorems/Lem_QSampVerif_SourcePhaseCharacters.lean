import Theorems.Lem_QSampVerif_PhaseTransport
import Theorems.Lem_QSampVerif_InstrumentFourier
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- Explicit characters for the actual equatorial phase coordinates and
computational X-key coordinates of the designated source sites. -/
def sourcePhaseCharacter {e z : ℕ} (ν : Labels e z) : AddChar (Labels e z) ℂ where
  toFun y := (∏ j, equatorCharacter (ν.1 j) (y.1 j)) * ∏ j, PauliBinary.sign (ν.2 j * y.2 j)
  map_zero_eq_one' := by simp [equatorCharacter]
  map_add_eq_mul' a b := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add, equatorCharacter_add,PauliBinary.sign_add,
      Finset.prod_mul_distrib]
    ring

private theorem eighthRoot_isPrimitive : IsPrimitiveRoot eighthRoot 8 := by
  unfold eighthRoot
  convert Complex.isPrimitiveRoot_exp 8 (by norm_num) using 1
  congr 1
  norm_num
  ring

private theorem equatorCharacter_atOne_injective : Function.Injective (fun a : ZMod 8 => equatorCharacter a 1) := by
  intro a b h
  simp only [equatorCharacter,mul_one] at h
  exact ZMod.val_injective 8 (eighthRoot_isPrimitive.pow_inj a.val_lt b.val_lt h)

private theorem sign_injective : Function.Injective PauliBinary.sign := by
  intro a b h
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl|rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl|rfl
  · rfl
  · have hNe : (1 : ℂ) = -1 := by simpa [PauliBinary.sign] using h
    norm_num at hNe
  · have hNe : (-1 : ℂ) = 1 := by simpa [PauliBinary.sign] using h
    norm_num at hNe
  · rfl

private theorem sourcePhaseCharacter_atEquator {e z : ℕ} (ν : Labels e z) (i : Fin e) :
    sourcePhaseCharacter ν (Pi.single i 1,0) = equatorCharacter (ν.1 i) 1 := by
  change ((∏ j, equatorCharacter (ν.1 j) ((Pi.single i 1 : Fin e → ZMod 8) j)) *
    ∏ j, PauliBinary.sign (ν.2 j * ((0 : Fin z → ZMod 2) j))) = _
  simp only [Pi.zero_apply,mul_zero,PauliBinary.sign_zero,Finset.prod_const_one,mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,equatorCharacter]
  · simp

private theorem sourcePhaseCharacter_atBasis {e z : ℕ} (ν : Labels e z) (i : Fin z) :
    sourcePhaseCharacter ν (0,Pi.single i 1) = PauliBinary.sign (ν.2 i) := by
  change ((∏ j, equatorCharacter (ν.1 j) ((0 : Fin e → ZMod 8) j)) *
    ∏ j, PauliBinary.sign (ν.2 j * ((Pi.single i 1 : Fin z → ZMod 2) j))) = _
  simp only [Pi.zero_apply,equatorCharacter,mul_zero,ZMod.val_zero,pow_zero,Finset.prod_const_one,one_mul]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,PauliBinary.sign]
  · simp

/-- Every character in the physical source Fourier inversion has one
frequency per designated local input. This is an exact parametrization
of all characters, including empty groups of either preparation type. -/
def sourcePhaseCharacterEquiv (e z : ℕ) : Labels e z ≃ AddChar (Labels e z) ℂ :=
  Equiv.ofBijective sourcePhaseCharacter <| (Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro a b h
    apply Prod.ext
    · funext i
      have hEval := congrArg (fun χ : AddChar (Labels e z) ℂ => χ (Pi.single i 1,0)) h
      simpa only [sourcePhaseCharacter_atEquator] using equatorCharacter_atOne_injective (by simpa only [sourcePhaseCharacter_atEquator] using hEval)
    · funext i
      have hEval := congrArg (fun χ : AddChar (Labels e z) ℂ => χ (0,Pi.single i 1)) h
      exact sign_injective (by simpa only [sourcePhaseCharacter_atBasis] using hEval),
    (AddChar.card_eq (α := Labels e z)).symm⟩

/-- The exact source Fourier inverse, now indexed by sitewise characters.
The consumed local phase can therefore be moved independently on each
of the designated equatorial and computational sites. -/
theorem sourcePhaseFourier_inversion {e z : ℕ} {A B : Type*}
    (K : Labels e z → Matrix B A ℂ) (y : Labels e z) :
    K y = ∑ ν : Labels e z, sourcePhaseCharacter ν y • instrumentFourierCoeff K (sourcePhaseCharacter ν) := by
  rw [instrumentFourier_inversion K y]
  exact ((sourcePhaseCharacterEquiv e z).sum_comp (fun χ => χ y • instrumentFourierCoeff K χ)).symm

theorem sourcePhaseCharacter_card (e z : ℕ) : Fintype.card (Labels e z) = 8^e * 2^z := by
  simp [Labels]

end

end QSampVerif
