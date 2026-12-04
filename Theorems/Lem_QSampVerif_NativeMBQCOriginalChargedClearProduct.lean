import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawCharacters
import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearProduct

set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 9800

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- A charged original horizontal plaintext branch acts only on the
physical addressed copy. The rest of the roster and an arbitrary
entangled spectator retain the exact original product factor. -/
theorem mbqcOriginalHorizontalCharacterClear_product {R S : Type*}
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (mode : MBQCHorizontalMode) (ψ : W × (Bool × R) → ℂ) (η : S → ℂ)
    (f g : MBQCOriginalKeyCharacter) (b : Bool) (q : W × W) (d : W) (x : Bool) (r : R) (s : S) :
    mbqcOriginalHorizontalCharacterClear mode (fun p : W × (Bool × (R × S)) =>
      ψ (p.1,p.2.1,p.2.2.1) * η p.2.2.2) f g b q d (x,r,s) =
      mbqcOriginalHorizontalCharacterClear mode ψ f g b q d (x,r) * η s := by
  let φ (p : W × (Bool × (R × S))) := ψ (p.1,p.2.1,p.2.2.1) * η p.2.2.2
  let U := mbqcHorizontalKnownTransform mode.angle
  let Er := nativeMBQCMeasuredChart R
  let Es := nativeMBQCMeasuredChart (R × S)
  let Ar := (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix Er Er
  let As := (U ⊗ₖ (1 : Matrix (R × S) (R × S) ℂ)).submatrix Es Es
  have hTransform (a : W) (y : Bool) : (As *ᵥ φ) (a,y,r,s) = (Ar *ᵥ ψ) (a,y,r) * η s := by
    unfold As Ar
    rw [Matrix.submatrix_mulVec_equiv,Matrix.submatrix_mulVec_equiv]
    let t := nativeMBQCMeasuredPair (a,y)
    change ((U ⊗ₖ (1 : Matrix (R × S) (R × S) ℂ)) *ᵥ (φ ∘ Es.symm)) (t,r,s) =
      ((U ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ (ψ ∘ Er.symm)) (t,r) * η s
    rw [mbqcKroneckerIdentityFiber,mbqcKroneckerIdentityFiber]
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change U t j * (ψ ((nativeMBQCMeasuredPair.symm j).1,(nativeMBQCMeasuredPair.symm j).2,r) * η s) = _
    rw [← mul_assoc]
    rfl
  let word := mbqcOriginalHorizontalCharacterGaugeIndex f g b
  let Vr := mbqcMeasuredCharacterGauge (A := Bool × R) word
  let Vs := mbqcMeasuredCharacterGauge (A := Bool × (R × S)) word
  have hGauge (a : W) (y : Bool) : (Vsᴴ *ᵥ (As *ᵥ φ)) (a,y,r,s) = (Vrᴴ *ᵥ (Ar *ᵥ ψ)) (a,y,r) * η s := by
    simp only [Vs,Vr,mbqcMeasuredCharacterGauge,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
    rw [mbqcKroneckerIdentityFiber,mbqcKroneckerIdentityFiber]
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have h := hTransform j y
    change _ * (As *ᵥ φ) (j,y,r,s) = (_ * (Ar *ᵥ ψ) (j,y,r)) * η s
    rw [h,mul_assoc]
  let weight := mbqcOriginalHorizontalCharacterLocal mode f g d b
  change weight * mbqcMeasuredRowClear mode (Vsᴴ *ᵥ (As *ᵥ φ)) q d (x,r,s) =
    (weight * mbqcMeasuredRowClear mode (Vrᴴ *ᵥ (Ar *ᵥ ψ)) q d (x,r)) * η s
  cases mode with
  | real γ =>
    simp only [mbqcMeasuredRowClear,teleportCopyBranch]
    rw [hGauge]
    ring
  | trap checked =>
    simp only [mbqcMeasuredRowClear,TrapCopy.trapDecodedPauliBranch]
    rw [hGauge]
    ring

end

end QSampVerif.NativeFixedTranscript
