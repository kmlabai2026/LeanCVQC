import Solutions.Sol_QSampVerif_lemma_4_3
import Theorems.Lem_QSampVerif_MeasurementFeedback
import Theorems.Lem_QSampVerif_PhaseTransport

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- The decoded bit used by the feedback uses the temporary bit mask and the raw
measurement. The verifier keeps only the updated key. -/
def decodedTeleportBit (b : Bool) (r : ZMod 2) : ZMod 2 :=
  ((xor b (decide (r = 1))).toNat : ℕ)

private theorem decodedTeleportBit_val (b : Bool) (r : ZMod 2) :
    (decodedTeleportBit b r).val = (xor b (decide (r = 1))).toNat := by
  cases b <;> have h : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  all_goals rcases h r with rfl | rfl <;> decide

private theorem maskedTeleportRow (r x : ZMod 2) (P : Matrix Bool Bool ℂ)
    (v : Bool × Bool → ℂ) (b q : Bool) :
    ((measurementPauliPad r x ⊗ₖ P) *ᵥ v) (b, q) =
      PauliBinary.sign (x * decodedTeleportBit b r) *
        (P *ᵥ fun w => v (xor b (decide (r = 1)), w)) q := by
  have h : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  rcases h r with rfl | rfl <;> rcases h x with rfl | rfl <;> cases b <;>
    simp [measurementPauliPad, pauliX, pauliZ, ZMod.val_one, PauliBinary.sign, decodedTeleportBit,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type] <;> ring

/-- The real copy's physical horizontal step before the computational-basis readout.
The input can be any left-wire amplitude vector. -/
noncomputable def encryptedRealTeleport (γ : ZMod 8) (x y r : ZMod 2) (t u : ZMod 8)
    (ψ : Bool → ℂ) : Bool × Bool → ℂ :=
  let k := updateCZ x t y u
  let V := (hadamard * gateT ^ (teleportInstruction γ k.1 k.2.1 r).val) ⊗ₖ (1 : Matrix Bool Bool ℂ)
  V *ᵥ (controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ
    (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2)))

/-- Each raw branch of encrypted real-copy teleportation implements the intended
Hadamard and phase gate, retains the updated pad, and has common amplitude magnitude
1 over the square root of two. The global phase is independent of the input vector. -/
theorem encryptedRealTeleport_branch (γ : ZMod 8) (x y r : ZMod 2) (t u : ZMod 8) (b : Bool) :
    let k := updateCZ x t y u
    let new := teleportOutputKeyEquiv (decodedTeleportBit b r) (k.2.2.1, k.2.2.2)
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∀ (ψ : Bool → ℂ) q,
      encryptedRealTeleport γ x y r t u ψ (b, q) =
        (phase * (Real.sqrt 2 : ℂ)⁻¹) *
          ((padXT new.1 new.2 * (hadamard * gateT ^ γ.val)) *ᵥ ψ) q := by
  let k := updateCZ x t y u
  let β := decodedTeleportBit b r
  let new := teleportOutputKeyEquiv β (k.2.2.1, k.2.2.2)
  let P := padXT k.2.2.1 k.2.2.2
  let U := hadamard * gateT ^ γ.val
  let V := hadamard * gateT ^ (teleportInstruction γ k.1 k.2.1 r).val
  let Q := measurementPauliPad r k.1
  obtain ⟨a, ha, hCZ⟩ := encryptedCZ_pad_order x y t u
  obtain ⟨f, hf, hMask⟩ := teleportInstruction_pad γ k.2.1 k.1 r
  have hStep : V * padXT k.1 k.2.1 = f • (Q * U) := by
    simpa only [V, Q, U, measurementPauliPad, Matrix.mul_assoc] using hMask
  have hBefore (ψ : Bool → ℂ) :
      encryptedRealTeleport γ x y r t u ψ =
        (a * f) • ((Q ⊗ₖ P) *ᵥ (((U ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ) *ᵥ
          (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2))) := by
    let w := fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2
    change (V ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
      (controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ w)) = _
    have hCZ' : controlled pauliZ * (padXT x t ⊗ₖ padXT y u) =
        a • ((padXT k.1 k.2.1 ⊗ₖ P) * controlled pauliZ) := hCZ
    have hLocal : (V ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (padXT k.1 k.2.1 ⊗ₖ P) =
        f • ((Q ⊗ₖ P) * (U ⊗ₖ (1 : Matrix Bool Bool ℂ))) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hStep, Matrix.smul_kronecker,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc
      _ = (V ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
          ((controlled pauliZ * (padXT x t ⊗ₖ padXT y u)) *ᵥ w) := by
        rw [Matrix.mulVec_mulVec (M := controlled pauliZ)]
      _ = a • (((V ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (padXT k.1 k.2.1 ⊗ₖ P)) *ᵥ
          (controlled pauliZ *ᵥ w)) := by
        rw [hCZ', Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec (M := V ⊗ₖ (1 : Matrix Bool Bool ℂ))]
      _ = _ := by
        rw [hLocal, Matrix.smul_mulVec, smul_smul, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec (M := U ⊗ₖ (1 : Matrix Bool Bool ℂ))]
  have hOld : P = survivingPadBeforeFeedback new.1 β new.2 := by
    rw [survivingPadBeforeFeedback_eq]
    exact congrArg (fun p : ZMod 2 × ZMod 8 => padXT p.1 p.2)
      ((teleportOutputKeyEquiv β).symm_apply_apply _).symm
  have hXX : pauliX ^ β.val * pauliX ^ β.val = (1 : Matrix Bool Bool ℂ) := by
    have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases h β with hβ | hβ
    · simp [hβ]
    · simp only [hβ, ZMod.val_one, pow_one]
      ext i j
      cases i <;> cases j <;> simp [pauliX, Matrix.mul_apply]
  have hUpdate : P * pauliX ^ β.val = feedbackPhase β new.2 • padXT new.1 new.2 := by
    rw [hOld, survivingPadBeforeFeedback_correct, Matrix.smul_mul, Matrix.mul_assoc, hXX, Matrix.mul_one]
  have hSign : ‖PauliBinary.sign (k.1 * β)‖ = 1 := by
    by_cases h : k.1 * β = 0 <;> simp [PauliBinary.sign, h]
  refine ⟨a * f * PauliBinary.sign (k.1 * β) * feedbackPhase β new.2,
    by simp only [norm_mul, ha, hf, hSign, norm_feedbackPhase, mul_one], fun ψ q => ?_⟩
  rw [hBefore]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [maskedTeleportRow r k.1 P]
  have hRow :
      (fun w => (((U ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ) *ᵥ
          (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2)) (xor b (decide (r = 1)), w)) =
        (Real.sqrt 2 : ℂ)⁻¹ • ((pauliX ^ β.val * U) *ᵥ ψ) := by
    funext w
    have h := congrFun (teleport_before_measurement γ ψ) (xor b (decide (r = 1)), w)
    simpa only [β, decodedTeleportBit_val, Pi.smul_apply, smul_eq_mul, U] using h
  rw [hRow, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUpdate,
    Matrix.smul_mul, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- A horizontal measurement preserves coherence with an arbitrary reference. Each
reference fiber sees the same scalar, so the formula applies to entangled inputs. -/
theorem encryptedRealTeleport_branch_with_reference {R : Type*}
    (γ : ZMod 8) (x y r : ZMod 2) (t u : ZMod 8) (b : Bool) :
    let k := updateCZ x t y u
    let new := teleportOutputKeyEquiv (decodedTeleportBit b r) (k.2.2.1, k.2.2.2)
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∀ (ψ : Bool × R → ℂ) (q : Bool) (z : R),
      encryptedRealTeleport γ x y r t u (fun a => ψ (a, z)) (b, q) =
        (phase * (Real.sqrt 2 : ℂ)⁻¹) *
          ((padXT new.1 new.2 * (hadamard * gateT ^ γ.val)) *ᵥ fun a => ψ (a, z)) q := by
  obtain ⟨phase, hNorm, h⟩ := encryptedRealTeleport_branch γ x y r t u b
  exact ⟨phase, hNorm, fun ψ q z => h (fun a => ψ (a, z)) q⟩

end QSampVerif
