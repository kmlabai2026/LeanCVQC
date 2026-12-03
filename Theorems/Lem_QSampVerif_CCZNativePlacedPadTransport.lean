import Theorems.Lem_QSampVerif_CCZNativeReadPadMatrices

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2

/-- Moving a physical cut to its actual global input and output positions
transports the two packet pad operators by the same position changes. -/
theorem nativePadTransport_place {m : ℕ} {A C D B : Type*}
    [Fintype A] [Fintype C] [Fintype D] [Fintype B]
    (W U : Matrix (Word m × A) C ℂ) (P₀ : Matrix C C ℂ) (P₁ : Matrix A A ℂ)
    (p : Word m × Word m) (s : ZMod 2) (src : D ≃ C) (dst : B ≃ A)
    (h : W * P₀ = PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁) * U)) :
    let row := (Equiv.refl (Word m)).prodCongr dst
    W.submatrix row src * P₀.submatrix src src =
      PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁.submatrix dst dst) * U.submatrix row src) := by
  dsimp only
  let row := (Equiv.refl (Word m)).prodCongr dst
  change W.submatrix row src * P₀.submatrix src src =
    PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁.submatrix dst dst) * U.submatrix row src)
  have hEntry : (wordPadMatrix p ⊗ₖ P₁).submatrix row row =
      wordPadMatrix p ⊗ₖ P₁.submatrix dst dst := rfl
  calc
    _ = (W * P₀).submatrix row src := Matrix.submatrix_mul_equiv W P₀ row src src
    _ = PauliBinary.sign s • (((wordPadMatrix p ⊗ₖ P₁) * U).submatrix row src) := by
      rw [h]
      rfl
    _ = _ := by rw [← Matrix.submatrix_mul_equiv (wordPadMatrix p ⊗ₖ P₁) U row row src, hEntry]

/-- Fold a group's fixed decoded correction into the physical output pad.
The measured word and its strict acceptance predicate retain their original
coordinates, and the only additional factor is a global Pauli sign. -/
theorem nativePadTransport_absorbOutput {m : ℕ} {A C : Type*}
    [Fintype A] [Fintype C]
    (W U : Matrix (Word m × A) C ℂ) (P₀ : Matrix C C ℂ)
    (Praw P₁ F : Matrix A A ℂ) (p : Word m × Word m) (s t : ZMod 2)
    (hW : W * P₀ = PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ Praw) * U))
    (hF : Praw = PauliBinary.sign t • (P₁ * Fᴴ)) :
    W * P₀ = PauliBinary.sign (s+t) • ((wordPadMatrix p ⊗ₖ P₁) *
      (((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ Fᴴ) * U)) := by
  rw [hW, hF, Matrix.kronecker_smul, Matrix.smul_mul, smul_smul, PauliBinary.sign_add,
    ← Matrix.mul_assoc (wordPadMatrix p ⊗ₖ P₁), ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- An independent prelude key update can be inserted immediately before the
clear and physical read preparation, carrying arbitrary reference states. -/
theorem nativePadTransport_prepend {m : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (W U : Matrix (Word m × A) C ℂ) (V Pbefore P₀ : Matrix C C ℂ) (P₁ : Matrix A A ℂ)
    (p : Word m × Word m) (s : ZMod 2)
    (hPrelude : V * Pbefore = P₀ * V)
    (hLoaded : W * P₀ = PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁) * U)) :
    (W * V) * Pbefore = PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁) * (U * V)) := by
  rw [Matrix.mul_assoc, hPrelude, ← Matrix.mul_assoc, hLoaded, Matrix.smul_mul, Matrix.mul_assoc]

end QSampVerif.CCZInjection
