import Theorems.Lem_QSampVerif_CCZLoadedPadRecursion

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker Classical

universe u

private abbrev Word (m : ℕ) := Fin m → ZMod 2

/-- Pointwise local tests for identifying a supplied ciphertext pad with the
pad reconstructed from the measured coordinates and terminal packet keys. -/
def loadedPadTransportAlong (m : ℕ → ℕ) (V : ℕ → Type u) [∀ k, Fintype (V k)]
    (W U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (P terminal : ∀ k, Matrix (V k) (V k) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Prop
  | k, 0, _ => P k = terminal k
  | k, h+1, p =>
    (∃ phase : ZMod 2,
      W k * P k = PauliBinary.sign phase • ((wordPadMatrix p.1 ⊗ₖ P (k+1)) * U k)) ∧
      loadedPadTransportAlong m V W U P terminal (k+1) h p.2

/-- Exact local transport and the terminal pad identify the entire
initial ciphertext pad, up to the product of its physical Pauli signs. -/
theorem backwardLoadedPads_identify {V : ℕ → Type u} [∀ k, Fintype (V k)]
    [∀ k, DecidableEq (V k)] (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (P terminal : ∀ k, Matrix (V k) (V k) ℂ)
    (k h : ℕ) (p : FutureUseMasks m k h)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hp : loadedPadTransportAlong m V W U P terminal k h p) :
    ∃ phase : ZMod 2, P k = PauliBinary.sign phase • backwardLoadedPads m V W U terminal k h p := by
  induction h generalizing k with
  | zero =>
    refine ⟨0,?_⟩
    simpa only [PauliBinary.sign_zero, one_smul, backwardLoadedPads, loadedPadTransportAlong] using hp
  | succ h ih =>
    rcases hp with ⟨⟨s,hs⟩,ht⟩
    obtain ⟨t,hTail⟩ := ih (k+1) p.2 (fun i hi₁ hi₂ => hW i (by omega) (by omega)) ht
    refine ⟨s+t,?_⟩
    calc
      P k = (W k)ᴴ * (W k * P k) := by rw [← Matrix.mul_assoc, hW k le_rfl (by omega), Matrix.one_mul]
      _ = PauliBinary.sign (s+t) •
          ((W k)ᴴ * (wordPadMatrix p.1 ⊗ₖ backwardLoadedPads m V W U terminal (k+1) h p.2) * U k) := by
        rw [hs, hTail, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
          Matrix.mul_smul, ← mul_smul, PauliBinary.sign_add]
      _ = _ := rfl

end QSampVerif.CCZInjection
