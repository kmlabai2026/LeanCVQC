import Theorems.Lem_QSampVerif_SourceBank

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms
open scoped Matrix

private noncomputable def eprScale (A : Type*) [Fintype A] : ℂ :=
  (Real.sqrt (Fintype.card A : ℝ) : ℂ)⁻¹

/-- Uniform maximally entangled amplitude on two copies of the basis. -/
noncomputable def eprAmplitude {A : Type*} [Fintype A] [DecidableEq A] (a b : A) : ℂ :=
  if a = b then eprScale A else 0

/-- Apply the transposed Alice report projector and keep both registers
until the explicit partial trace. -/
noncomputable def steeredAmplitude {A : Type*} [Fintype A] [DecidableEq A]
    (P : Matrix A A ℂ) (a b : A) : ℂ :=
  P.transpose.mulVec (fun i => eprAmplitude i b) a

private theorem steeredAmplitude_entry {A : Type*} [Fintype A] [DecidableEq A]
    (P : Matrix A A ℂ) (a b : A) :
    steeredAmplitude P a b = eprScale A * P b a := by
  simp [steeredAmplitude, eprAmplitude, Matrix.mulVec, dotProduct, mul_ite, mul_comm]

private theorem eprScale_mul_star {A : Type*} [Fintype A] [Nonempty A] :
    eprScale A * star (eprScale A) = (Fintype.card A : ℂ)⁻¹ := by
  have hSq : (Real.sqrt (Fintype.card A : ℝ) : ℂ) ^ 2 = (Fintype.card A : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card A : ℝ))
  have hStar : star (eprScale A) = eprScale A := by
    simp only [eprScale, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hStar, eprScale, ← pow_two, inv_pow, hSq]

/-- The verifier's label keeps its branch mass. Tracing the measured half of
the shared EPR state gives the intended subnormalized state on the other half. -/
noncomputable def steeredDensity {A : Type*} [Fintype A] [DecidableEq A] (P : Matrix A A ℂ) :
    Matrix A A ℂ :=
  Matrix.of fun b c => ∑ a, steeredAmplitude P a b * star (steeredAmplitude P a c)

theorem steeredDensity_eq_projector {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (P : Matrix A A ℂ) (hAdjoint : Pᴴ = P) (hProjector : P * P = P) :
    steeredDensity P = (Fintype.card A : ℂ)⁻¹ • P := by
  ext b c
  have hMatrix : (P * Pᴴ) b c = P b c := congrFun (congrFun (by rw [hAdjoint, hProjector]) b) c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hMatrix
  simp only [steeredDensity, Matrix.of_apply, Matrix.smul_apply, steeredAmplitude_entry, star_mul, smul_eq_mul]
  calc
    _ = ∑ a, (eprScale A * star (eprScale A)) * (P b a * star (P c a)) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [eprScale_mul_star, ← Finset.mul_sum, hMatrix]

/-- Exact ideal preparation of the nine-qubit bank from the honest mixed
basis measurement. The secret outcome has its full unnormalized weight. -/
theorem honestMixedPreparation {n : ℕ} (w : Fin n → Fin 5) (v : Qubits n) :
    steeredDensity (sourceBankState w v) = (2 : ℂ)⁻¹ ^ n • sourceBankState w v := by
  have hId : sourceBankState w v * sourceBankState w v = sourceBankState w v := by
    simp [sourceBankState_mul]
  rw [steeredDensity_eq_projector _ (sourceBankState_hermitian w v) hId]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, inv_pow]

theorem honestMixedPreparation_probability {n : ℕ} (w : Fin n → Fin 5) (v : Qubits n) :
    (steeredDensity (sourceBankState w v)).trace = (2 : ℂ)⁻¹ ^ n := by
  rw [honestMixedPreparation, Matrix.trace_smul, sourceBankState_trace, smul_eq_mul, mul_one]

end QSampVerif.HNTest
