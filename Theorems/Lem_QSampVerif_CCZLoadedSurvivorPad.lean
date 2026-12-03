import Theorems.Lem_QSampVerif_CCZLoadedPacketRouting

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m

/-- A pad on all surviving packets can pass through the actual raw-word
projection. No assumption is made about entanglement with the consumed word. -/
theorem measuredWordSlice_mul_survivor {m : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (y : Word m) (P : Matrix A A ℂ) :
    measuredWordSlice y * ((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ P) = P * measuredWordSlice y := by
  ext a x
  change (∑ j : Word m × A, (if j.1 = y ∧ j.2 = a then (1 : ℂ) else 0) *
      ((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ P) j x) =
    ∑ j : A, P a j * (if x.1 = y ∧ x.2 = j then (1 : ℂ) else 0)
  rw [Finset.sum_eq_single (y,a)]
  · simp only [and_self, if_true, one_mul]
    change (1 : Matrix (Word m) (Word m) ℂ) y x.1 * P a x.2 =
      ∑ j : A, P a j * (if x.1 = y ∧ x.2 = j then (1 : ℂ) else 0)
    rw [Matrix.one_apply]
    by_cases hx : x.1 = y
    · simp [hx]
    · have hy : y ≠ x.1 := Ne.symm hx
      simp [hx, hy]
  · intro j _ hj
    have he : ¬ (j.1 = y ∧ j.2 = a) := fun h => hj (Prod.ext h.1 h.2)
    simp [he]
  · simp

/-- Detach the surviving pad from the entire inner accepted operator, before
composing with the one shared raw/history-dependent ciphertext residual. -/
theorem measuredWordSlice_twirl_survivor {m : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (y : Word m) (P : Matrix A A ℂ)
    (ρ : Matrix (Word m × A) (Word m × A) ℂ) :
    let U := (1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ P
    let H := measuredWordSlice (A := A) y
    H * (U * ρ * Uᴴ) * Hᴴ = P * (H * ρ * Hᴴ) * Pᴴ := by
  let U := (1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ P
  let H := measuredWordSlice (A := A) y
  have h : H * U = P * H := measuredWordSlice_mul_survivor y P
  change H * (U * ρ * Uᴴ) * Hᴴ = _
  calc
    _ = (H * U) * ρ * (H * U)ᴴ := by
      simp only [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [h]
      simp only [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem amplitudeDensity_survivor {A B : Type*} [Fintype A]
    (K : Matrix B A ℂ) (ψ : A → ℂ) :
    amplitudeDensity (K *ᵥ ψ) = K * amplitudeDensity ψ * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- One actual raw cut transfers to the next initialized ciphertext form.
The same surviving-key operator encrypts all compatible inner outcomes, and
the retained Fourier coefficient is shared by all these inner branches. -/
theorem loadedRawRead_sharedResidual_survivingPad {m : ℕ} {C A B : Type*}
    [Fintype C] [Fintype A] [DecidableEq C] [DecidableEq A]
    (W : Matrix (Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (Word m × B) (Word m × A) ℂ)
    (accept : Word m → Finset (Word m)) (raw : Word m)
    (seed : Key m → C → ℂ) (prepared : Word m × A → ℂ)
    (P : Matrix A A ℂ) (phase : Key m → ZMod 2)
    (hPrep : ∀ p, W *ᵥ seed p = PauliBinary.sign (phase p) •
      measuredBasisPad p (((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ P) *ᵥ prepared)) :
    let J := M * (W * G * Wᴴ)
    (Fintype.card (Key m) : ℂ)⁻¹ •
      (∑ p : Key m, if raw + p.1 ∈ accept raw then
        amplitudeDensity (fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed p))) (raw,b))
      else 0) =
    ∑ q : Key m, let R := retainedPauliResidual (keepMeasuredWord J) q raw
      R * (P * (∑ y ∈ accept raw, let H := measuredWordSlice (A := A) (y + q.1)
        H * amplitudeDensity prepared * Hᴴ) * Pᴴ) * Rᴴ := by
  classical
  rw [loadedRawRead_sharedResidual W hW G M accept raw seed _ phase hPrep]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  dsimp only
  simp only [amplitudeDensity_survivor, measuredWordSlice_twirl_survivor, Matrix.mul_sum, Matrix.sum_mul]

end QSampVerif.CCZInjection
