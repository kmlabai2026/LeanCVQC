import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearRows
import Theorems.Lem_QSampVerif_MBQCRealPauliRecord

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev W := Fin 1 → ZMod 2

theorem mbqcKroneckerIdentityFiber {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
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
    rw [mbqcKroneckerIdentityFiber,mbqcKroneckerIdentityFiber]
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

private theorem measuredBit_add (a b : W) :
    nativeMBQCMeasuredBit (a+b) = xor (nativeMBQCMeasuredBit a) (nativeMBQCMeasuredBit b) := by
  change decide (a 0+b 0 = 1) = xor (decide (a 0 = 1)) (decide (b 0 = 1))
  exact (by decide : ∀ x y : ZMod 2, decide (x+y = 1) = xor (decide (x = 1)) (decide (y = 1))) (a 0) (b 0)

private theorem measuredBit_sign (a b : W) :
    PauliBinary.sign (a ⬝ᵥ b) = (if nativeMBQCMeasuredBit a && nativeMBQCMeasuredBit b then (-1 : ℂ) else 1) := by
  rw [dotProduct,Fin.sum_univ_one]
  change PauliBinary.sign (a 0 * b 0) = (if decide (a 0 = 1) && decide (b 0 = 1) then (-1 : ℂ) else 1)
  obtain ha | ha := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (a 0) <;>
    obtain hb | hb := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (b 0) <;> simp [ha,hb,PauliBinary.sign]

/-- With its actual fresh right-hand input, the original real horizontal
clear row is the exact recorded one-qubit teleportation used by the
faulty-copy analysis, on each arbitrary entangled spectator fiber. -/
theorem nativeMBQCOriginalHorizontalClearRow_realRecord {R : Type*} [Fintype R] [DecidableEq R]
    (γ : ZMod 8) (ψ : Bool × R → ℂ) (q : W × W) (d : W) (b : Bool) (r : R) :
    nativeMBQCOriginalHorizontalClearRow (.real γ) (fun p : W × (Bool × R) =>
      ψ (nativeMBQCMeasuredBit p.1,p.2.2) * equatorialState 0 p.2.1) q d (b,r) =
      realTeleportPauliRecord γ (nativeMBQCMeasuredBit q.1) (nativeMBQCMeasuredBit q.2)
        (fun bit => ψ (bit,r)) (nativeMBQCMeasuredBit d,b) := by
  let U := mbqcHorizontalKnownTransform γ
  let E := nativeMBQCMeasuredChart R
  let A := (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix E E
  let φ (p : W × (Bool × R)) := ψ (nativeMBQCMeasuredBit p.1,p.2.2) * equatorialState 0 p.2.1
  have hInput : (fun t : Bool × Bool => (φ ∘ E.symm) (t,r)) =
      fun t => ψ (t.1,r) * equatorialState 0 t.2 := by
    funext t
    change ψ (nativeMBQCMeasuredBit (nativeMBQCMeasuredBit.symm t.1),r) * equatorialState 0 t.2 = _
    rw [Equiv.apply_symm_apply]
  have hEval (z : W) (c : Bool) : (A *ᵥ φ) (z,c,r) =
      (U *ᵥ (fun t : Bool × Bool => ψ (t.1,r) * equatorialState 0 t.2)) (nativeMBQCMeasuredBit z,c) := by
    unfold A
    rw [Matrix.submatrix_mulVec_equiv]
    change ((U ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ (φ ∘ E.symm)) ((nativeMBQCMeasuredBit z,c),r) = _
    rw [mbqcKroneckerIdentityFiber,hInput]
  change PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) * (A *ᵥ φ) (d+q.1,xor b (nativeMBQCMeasuredBit d),r) = _
  rw [hEval,measuredBit_sign,measuredBit_add]
  unfold realTeleportPauliRecord
  rw [TrapCopy.measuredTrapPauli_mulVec]
  rfl

/-- On an original real-copy row with its fresh successor, the
logical teleportation carries only the measured Pauli X fault. The Z
label and private decoded row remain in the scalar at that clock. -/
theorem nativeMBQCOriginalHorizontalClearRow_realFactor {R : Type*} [Fintype R] [DecidableEq R]
    (γ : ZMod 8) (ψ : Bool × R → ℂ) (q : W × W) (d : W) (b : Bool) (r : R) :
    let flip := nativeMBQCMeasuredBit q.1
    let sign := nativeMBQCMeasuredBit q.2
    let row := nativeMBQCMeasuredBit d
    nativeMBQCOriginalHorizontalClearRow (.real γ) (fun p : W × (Bool × R) =>
      ψ (nativeMBQCMeasuredBit p.1,p.2.2) * equatorialState 0 p.2.1) q d (b,r) =
      ((if sign && xor row flip then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) *
        ((pauliX ^ flip.toNat * (hadamard * gateT ^ γ.val)) *ᵥ fun a => ψ (a,r)) b := by
  intro flip sign row
  exact (nativeMBQCOriginalHorizontalClearRow_realRecord γ ψ q d b r).trans
    (realTeleportPauliRecord_factor γ flip sign (fun a => ψ (a,r)) row b)

/-- The original clear trap row is the recorded measured-register
Pauli response used by the trap product proof, on each arbitrary
spectator fiber and with the original no-feedback convention. -/
theorem nativeMBQCOriginalHorizontalClearRow_trapRecord {R : Type*} [Fintype R] [DecidableEq R]
    (checked : Bool) (ψ : W × (Bool × R) → ℂ) (q : W × W) (d : W) (b : Bool) (r : R) :
    let U := mbqcHorizontalKnownTransform (.trap checked : MBQCHorizontalMode).angle
    let before := U *ᵥ fun t : Bool × Bool => ψ (nativeMBQCMeasuredBit.symm t.1,t.2,r)
    let pauli := TrapCopy.measuredTrapPauli (nativeMBQCMeasuredBit q.1) (nativeMBQCMeasuredBit q.2)
    nativeMBQCOriginalHorizontalClearRow (.trap checked) ψ q d (b,r) =
      ((pauli ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ before) (nativeMBQCMeasuredBit d,b) := by
  intro U before pauli
  let E := nativeMBQCMeasuredChart R
  let A := (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix E E
  have hEval (z : W) : (A *ᵥ ψ) (z,b,r) = before (nativeMBQCMeasuredBit z,b) := by
    unfold A
    rw [Matrix.submatrix_mulVec_equiv]
    change ((U ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ (ψ ∘ E.symm)) ((nativeMBQCMeasuredBit z,b),r) = _
    rw [mbqcKroneckerIdentityFiber]
    rfl
  change PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) * (A *ᵥ ψ) (d+q.1,b,r) = _
  rw [hEval,measuredBit_sign,measuredBit_add]
  exact (TrapCopy.measuredTrapPauli_mulVec _ _ before (nativeMBQCMeasuredBit d) b).symm

end QSampVerif.NativeFixedTranscript
