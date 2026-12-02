import Theorems.Lem_QSampVerif_RealCopyColumn

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- The vertical operation updates its two pads without acting on the remaining
workspace. Its global phase is common to every reference basis coordinate. -/
theorem encryptedVerticalCZ_transport {R : Type*} [Fintype R] [DecidableEq R]
    (x y : ZMod 2) (t u : ZMod 8) (rest : Matrix R R ℂ) :
    let k := updateCZ x t y u
    let CZ := controlled pauliZ ⊗ₖ (1 : Matrix R R ℂ)
    ∃ c : ℂ, ‖c‖ = 1 ∧
      CZ * ((padXT x t ⊗ₖ padXT y u) ⊗ₖ rest) =
        c • (((padXT k.1 k.2.1 ⊗ₖ padXT k.2.2.1 k.2.2.2) ⊗ₖ rest) * CZ) := by
  obtain ⟨c, hNorm, h⟩ := encryptedCZ_pad_order x y t u
  refine ⟨c, hNorm, ?_⟩
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.smul_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Matrices are applied in increasing sweep order. -/
noncomputable def realSweepProduct {A : Type*} [Fintype A] [DecidableEq A]
    (M : ℕ → Matrix A A ℂ) : ℕ → Matrix A A ℂ
  | 0 => 1
  | n + 1 => M n * realSweepProduct M n

/-- Combine the local horizontal and vertical operator identities along the
ordered sweep. This uses the precise updated pad after each earlier raw report. -/
theorem realSweep_transport {A : Type*} [Fintype A] [DecidableEq A]
    (physical logical pad : ℕ → Matrix A A ℂ) (coeff : ℕ → ℂ) (n : ℕ)
    (step : ∀ j < n, physical j * pad j = coeff j • (pad (j + 1) * logical j)) :
    realSweepProduct physical n * pad 0 =
      (∏ j ∈ Finset.range n, coeff j) • (pad n * realSweepProduct logical n) := by
  induction n with
  | zero => simp [realSweepProduct]
  | succ n ih =>
    have h := ih (fun j hj => step j (by omega))
    simp only [realSweepProduct, Finset.prod_range_succ]
    calc
      _ = physical n * (realSweepProduct physical n * pad 0) := by rw [Matrix.mul_assoc]
      _ = (∏ j ∈ Finset.range n, coeff j) • ((physical n * pad n) * realSweepProduct logical n) := by
        rw [h, Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by rw [step n (by omega), Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

/-- The transport equation is exact on an arbitrary unnormalized density, with
the product of the raw report probabilities and the final retained pad explicit. -/
theorem realSweep_density {A : Type*} [Fintype A] [DecidableEq A]
    (physical logical pad : ℕ → Matrix A A ℂ) (coeff : ℕ → ℂ) (n : ℕ)
    (step : ∀ j < n, physical j * pad j = coeff j • (pad (j + 1) * logical j))
    (ρ : Matrix A A ℂ) :
    let W := realSweepProduct physical n * pad 0
    let L := pad n * realSweepProduct logical n
    W * ρ * Wᴴ = (∏ j ∈ Finset.range n, Complex.ofReal (‖coeff j‖ ^ 2)) • (L * ρ * Lᴴ) := by
  let W := realSweepProduct physical n * pad 0
  let L := pad n * realSweepProduct logical n
  let c := ∏ j ∈ Finset.range n, coeff j
  have hTransport : W = c • L := realSweep_transport physical logical pad coeff n step
  have hScale : star c * c = ∏ j ∈ Finset.range n, Complex.ofReal (‖coeff j‖ ^ 2) := by
    have h (a : ℂ) : star a * a = Complex.ofReal (‖a‖ ^ 2) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [c, star_prod, ← Finset.prod_mul_distrib, h]
  change W * ρ * Wᴴ = _
  simp only [hTransport, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hScale, L]

end QSampVerif
