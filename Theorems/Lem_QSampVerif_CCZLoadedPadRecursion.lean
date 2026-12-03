import Theorems.Lem_QSampVerif_CCZLoadedSuffixReplay

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker Classical

universe u

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m

private theorem measuredBasisPad_matrix {m : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (p : Key m) (ψ : Word m × A → ℂ) :
    (wordPadMatrix p ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ ψ = measuredBasisPad p ψ := by
  funext x
  change (∑ z : Word m × A, (wordPadMatrix p x.1 z.1 * (1 : Matrix A A ℂ) x.2 z.2) * ψ z) =
    PauliBinary.sign (p.2 ⬝ᵥ (x.1+p.1)) * ψ (x.1+p.1,x.2)
  simp only [wordPadMatrix_entry, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem measuredBasisPad_tensor {m : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (p : Key m) (S : Matrix A A ℂ) (ψ : Word m × A → ℂ) :
    (wordPadMatrix p ⊗ₖ S) *ᵥ ψ =
      measuredBasisPad p (((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ S) *ᵥ ψ) := by
  rw [← measuredBasisPad_matrix, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Propagate the independent measured word pads backwards through the
loaded physical preparations and a specified under-pad circuit. This
constructs every intermediate pad operator from its remaining tape alone. -/
noncomputable def backwardLoadedPads (m : ℕ → ℕ) (V : ℕ → Type u) [∀ k, Fintype (V k)]
    (W U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (terminal : ∀ k, Matrix (V k) (V k) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (V k) (V k) ℂ
  | k, 0, _ => terminal k
  | k, h+1, p =>
    (W k)ᴴ * (wordPadMatrix p.1 ⊗ₖ backwardLoadedPads m V W U terminal (k+1) h p.2) * U k

/-- Each backward-propagated pad satisfies the exact transport condition of
the complete original-pad replay, without an intermediate hypothesis. -/
theorem backwardLoadedPads_transport {V : ℕ → Type u} [∀ k, Fintype (V k)]
    [∀ k, DecidableEq (V k)] (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (terminal : ∀ k, Matrix (V k) (V k) ℂ) (k h : ℕ) (hW : W k * (W k)ᴴ = 1)
    (p : Key (m k)) (tail : FutureUseMasks m (k+1) h) (ψ : V k → ℂ) :
    W k *ᵥ (backwardLoadedPads m V W U terminal k (h+1) (p,tail) *ᵥ ψ) =
      measuredBasisPad p (((1 : Matrix (Word (m k)) (Word (m k)) ℂ) ⊗ₖ
        backwardLoadedPads m V W U terminal (k+1) h tail) *ᵥ (U k *ᵥ ψ)) := by
  let A := wordPadMatrix p ⊗ₖ backwardLoadedPads m V W U terminal (k+1) h tail
  change W k *ᵥ (((W k)ᴴ * A * U k) *ᵥ ψ) = _
  have hM : W k * ((W k)ᴴ * A * U k) = A * U k := by
    calc
      _ = (W k * (W k)ᴴ) * A * U k := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec]
  exact measuredBasisPad_tensor _ _ _

/-- With backward-propagated pad matrices, the only physical identification
left for an instantiated circuit is its initially loaded ciphertext. -/
theorem physicalLoadedSuffix_backward_eq_twirled {V : ℕ → Type u}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (m : ℕ → ℕ) (last : ℕ)
    (W U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (hW : ∀ k, k < last → (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1)
    (M : ∀ k, Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, Word (m k)) (accept : ∀ k, Word (m k) → Finset (Word (m k)))
    (terminal : ∀ k, Matrix (V k) (V k) ℂ)
    (k h : ℕ) (hEnd : physicalReadPathEnd k h = last)
    (G : Matrix (V k) (V k) ℂ) (ψ : V k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ p : FutureUseMasks m k h, physicalLoadedSuffix m V W M raw accept k h p
        (amplitudeDensity (G *ᵥ (backwardLoadedPads m V W U terminal k h p *ᵥ ψ)))) =
      twirledLoadedSuffix m V W U M raw accept terminal k h G ψ := by
  apply physicalLoadedSuffix_eq_twirled m last W U (fun i hi => (hW i hi).1) M raw accept
    (backwardLoadedPads m V W U terminal) (fun _ _ _ _ => 0) _ k h hEnd G ψ
  intro i j hj p tail φ
  have hi : i < last := by
    rw [← hj, physicalReadPathEnd_eq_add]
    omega
  simp only [PauliBinary.sign_zero, one_smul]
  exact backwardLoadedPads_transport m W U terminal i j (hW i hi).2 p tail φ

end QSampVerif.CCZInjection
