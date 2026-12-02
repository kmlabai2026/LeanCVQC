import Theorems.Lem_QSampVerif_CCZUseRetainedLayer

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Matrix Classical

/-- Pure amplitude equations with a retained two-dimensional reference determine
every local instrument entry, including coherences. The basis used for the input
may be the logical basis of an encoded block. -/
theorem localUseKernel_of_reference {I H J A B : Type*}
    [Fintype H] [Fintype J] [Fintype A] [DecidableEq A]
    (actual : I → H → Matrix B A ℂ) (ideal : I → J → Matrix B A ℂ)
    (w : I → ℂ)
    (h : ∀ i (ψ : A → Bool → ℂ) u v,
      (∑ z, ((actual i z) *ᵥ (ψ · false)) u * star (((actual i z) *ᵥ (ψ · true)) v)) =
        w i * ∑ z, ((ideal i z) *ᵥ (ψ · false)) u * star (((ideal i z) *ᵥ (ψ · true)) v))
    (i : I) (u v : B) (x y : A) :
    localUseKernel actual i u v x y = w i * localUseKernel ideal i u v x y := by
  let ψ (a : A) (r : Bool) : ℂ := if a = (if r then y else x) then 1 else 0
  simpa only [localUseKernel, ψ, Bool.false_eq_true, if_false, if_true, Matrix.mulVec, dotProduct,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
    using h i ψ u v

/-- Run a fixed report path whose ciphertext or logical registers can change at each cut. -/
def followUsePath {V : ℕ → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    (step : ∀ i, V i →ₗ[ℂ] V (i + 1)) : (n : ℕ) → V 0 →ₗ[ℂ] V n
  | 0 => LinearMap.id
  | n + 1 => (step n).comp (followUsePath step n)

/-- Compose the local accepted-branch equations while changing the live encryption map
at every cut. The exact physical path weight is the product of its own raw-report factors. -/
theorem followUsePath_encode {P L : ℕ → Type*}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module ℂ (P i)]
    [∀ i, AddCommMonoid (L i)] [∀ i, Module ℂ (L i)]
    (actual : ∀ i, P i →ₗ[ℂ] P (i + 1)) (ideal : ∀ i, L i →ₗ[ℂ] L (i + 1))
    (encode : ∀ i, L i →ₗ[ℂ] P i) (w : ℕ → ℂ)
    (h : ∀ i ρ, actual i (encode i ρ) = w i • encode (i + 1) (ideal i ρ))
    (n : ℕ) (ρ : L 0) :
    followUsePath actual n (encode 0 ρ) =
      (∏ i ∈ Finset.range n, w i) • encode n (followUsePath ideal n ρ) := by
  induction n with
  | zero => simp [followUsePath]
  | succ n ih =>
    simp only [followUsePath, LinearMap.comp_apply, ih, LinearMap.map_smul, h,
      smul_smul, Finset.prod_range_succ]

end QSampVerif.CCZInjection
