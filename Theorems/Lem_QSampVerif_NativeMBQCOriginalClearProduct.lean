import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearRows

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev W := Fin 1 → ZMod 2

private theorem kronecker_identity_fiber {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (M : Matrix A A ℂ) (ψ : A × R → ℂ) (a : A) (r : R) :
    ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) (a,r) = (M *ᵥ fun z => ψ (z,r)) a := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The original horizontal clear row affects just its own copy.
The exact Pauli and decoded feedback preserve any additional
spectator factor in the clear product. -/
theorem nativeMBQCOriginalHorizontalClearRow_product {R S : Type*}
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (mode : MBQCHorizontalMode) (ψ : W × (Bool × R) → ℂ) (η : S → ℂ)
    (q : W × W) (d : W) (b : Bool) (r : R) (s : S) :
    nativeMBQCOriginalHorizontalClearRow mode (fun p : W × (Bool × (R × S)) =>
      ψ (p.1,p.2.1,p.2.2.1) * η p.2.2.2) q d (b,r,s) =
      nativeMBQCOriginalHorizontalClearRow mode ψ q d (b,r) * η s := by
  let φ (p : W × (Bool × (R × S))) := ψ (p.1,p.2.1,p.2.2.1) * η p.2.2.2
  let U := mbqcHorizontalKnownTransform mode.angle
  let Er := nativeMBQCMeasuredChart R
  let Es := nativeMBQCMeasuredChart (R × S)
  let Ar := (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix Er Er
  let As := (U ⊗ₖ (1 : Matrix (R × S) (R × S) ℂ)).submatrix Es Es
  have hTransform (a : W) (p : Bool) :
      (As *ᵥ φ) (a,p,r,s) = (Ar *ᵥ ψ) (a,p,r) * η s := by
    unfold As Ar
    rw [Matrix.submatrix_mulVec_equiv,Matrix.submatrix_mulVec_equiv]
    let t := nativeMBQCMeasuredPair (a,p)
    change ((U ⊗ₖ (1 : Matrix (R × S) (R × S) ℂ)) *ᵥ (φ ∘ Es.symm)) (t,r,s) =
      ((U ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ (ψ ∘ Er.symm)) (t,r) * η s
    rw [kronecker_identity_fiber,kronecker_identity_fiber]
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change U t j * (ψ ((nativeMBQCMeasuredPair.symm j).1,(nativeMBQCMeasuredPair.symm j).2,r) * η s) = _
    rw [← mul_assoc]
    rfl
  cases mode with
  | real angle =>
    change PauliBinary.sign (q.2 ⬝ᵥ (d + q.1)) *
        (As *ᵥ φ) (d+q.1,xor b (decide (d 0 = 1)),r,s) =
      (PauliBinary.sign (q.2 ⬝ᵥ (d + q.1)) * (Ar *ᵥ ψ) (d+q.1,xor b (decide (d 0 = 1)),r)) * η s
    rw [hTransform,mul_assoc]
  | trap checked =>
    change PauliBinary.sign (q.2 ⬝ᵥ (d + q.1)) * (As *ᵥ φ) (d+q.1,b,r,s) =
      (PauliBinary.sign (q.2 ⬝ᵥ (d + q.1)) * (Ar *ᵥ ψ) (d+q.1,b,r)) * η s
    rw [hTransform,mul_assoc]

end QSampVerif.NativeFixedTranscript
