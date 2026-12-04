import Theorems.Lem_QSampVerif_NativeMBQCJointReference
import Theorems.Lem_QSampVerif_CCZDiscardedPadAverage
import Theorems.Lem_QSampVerif_FactorizableInputMass

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

namespace QSampVerif.NativeFixedTranscript

open CCZInjection
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

/-- Move a discarded terminal coordinate to a secret-independent outer
basis label. The earlier prover memory and all other registers stay. -/
noncomputable def discardedResourceResidual {A R B : Type*} [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (K : Matrix B (A × R) ℂ) (a : A) : Matrix B R ℂ :=
  ((Real.sqrt (Fintype.card A) : ℂ)⁻¹) • (K * discardedBasisInclusion (R := R) a)

private theorem discardedResourceResidual_factor {A R B : Type*}
    [Fintype A] [Nonempty A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (K : Matrix B (A × R) ℂ) (a : A) (σ : Matrix R R ℂ) :
    discardedResourceResidual K a * σ * (discardedResourceResidual K a)ᴴ =
      ((Fintype.card A : ℝ)⁻¹ : ℂ) • (K * (discardedBasisInclusion (R := R) a * σ *
        (discardedBasisInclusion (R := R) a)ᴴ) * Kᴴ) := by
  let c : ℂ := (Real.sqrt (Fintype.card A) : ℂ)⁻¹
  have hCast : (Fintype.card A : ℂ) = ((Fintype.card A : ℝ) : ℂ) := by simp
  have hSquare : (Real.sqrt (Fintype.card A) : ℂ) * (Real.sqrt (Fintype.card A) : ℂ) = (Fintype.card A : ℂ) := by
    rw [hCast,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
  have hC : star c * c = ((Fintype.card A : ℝ)⁻¹ : ℂ) := by
    unfold c
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal,← mul_inv,hSquare,← hCast]
  change (c • (K * discardedBasisInclusion a)) * σ * (c • (K * discardedBasisInclusion a))ᴴ = _
  simp only [Matrix.smul_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,smul_smul,hC,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Averaging the terminal pad of a discarded register admits a literal
basis-ensemble outer decomposition with the retained plaintext untouched. -/
theorem discardedResourceResidual_reconstruct {A R B : Type*}
    [Fintype A] [Nonempty A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (K : Matrix B (A × R) ℂ) (σ : Matrix R R ℂ) :
    (∑ a : A, discardedResourceResidual K a * σ * (discardedResourceResidual K a)ᴴ) =
      K * ((((Fintype.card A : ℝ)⁻¹ : ℂ) • (1 : Matrix A A ℂ)) ⊗ₖ σ) * Kᴴ := by
  simp only [discardedResourceResidual_factor]
  rw [← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,sum_discardedBasisInclusions,
    Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul]

/-- The outer basis ensemble preserves the full joint Kraus budget when
trap outputs or surplus real leaves lose their final pad keys. -/
theorem discardedResourceResidual_jointKraus {I A R B : Type*}
    [Fintype I] [Fintype A] [Nonempty A] [Fintype R] [Fintype B] [DecidableEq A] [DecidableEq R]
    (K : I → Matrix B (A × R) ℂ) (hK : (∑ i, (K i)ᴴ * K i) ≤ 1) :
    (∑ i : I, ∑ a : A, (discardedResourceResidual (K i) a)ᴴ * discardedResourceResidual (K i) a) ≤ 1 := by
  let G (p : I × A) := discardedResourceResidual (K p.1) p.2
  have h := krausFamily_of_reference_le G (by
    intro σ hσ
    let d : ℝ := (Fintype.card A : ℝ)⁻¹
    let Ω := ((d : ℂ) • (1 : Matrix A A ℂ)) ⊗ₖ σ
    have hΩ : Ω.PosSemidef := by
      have hScale : (d : ℂ) • (1 : Matrix A A ℂ) = d • (1 : Matrix A A ℂ) := by
        ext i j
        simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
      unfold Ω
      rw [hScale]
      exact (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ d)).kronecker hσ
    have hTrace : Ω.trace = σ.trace := by
      have hCard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      unfold Ω d
      rw [Matrix.trace_kronecker,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Complex.ofReal_inv,
        Complex.ofReal_natCast,inv_mul_cancel₀ hCard,one_mul]
    rw [Fintype.sum_prod_type]
    have hEq (i : I) : (∑ a : A, refMass σ (G (i,a))) = refMass Ω (K i) := by
      simp only [G,refMass,← Complex.re_sum,← Matrix.trace_sum]
      simpa only [Ω,d,Complex.ofReal_inv] using
        congrArg (fun M : Matrix B B ℂ => M.trace.re) (discardedResourceResidual_reconstruct (K i) σ)
    simp only [hEq]
    exact (referenceMass_family_le Ω hΩ K hK).trans_eq (congrArg Complex.re hTrace))
  simpa only [Fintype.sum_prod_type,G] using h

end QSampVerif.NativeFixedTranscript
