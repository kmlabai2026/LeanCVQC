import Theorems.Lem_QSampVerif_SourceBank

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate

/-- The maximally entangled pair in the computational basis of the requested register. -/
noncomputable def sourceEPR {Q : Type*} [Fintype Q] [DecidableEq Q] : Q × Q → ℂ :=
  fun p => if p.1 = p.2 then (Real.sqrt (Fintype.card Q : ℝ) : ℂ)⁻¹ else 0

private theorem sourceEPR_project {Q : Type*} [Fintype Q] [DecidableEq Q] (P : Matrix Q Q ℂ) :
    ((P.map star) ⊗ₖ (1 : Matrix Q Q ℂ)) *ᵥ sourceEPR =
      fun p : Q × Q => (Real.sqrt (Fintype.card Q : ℝ) : ℂ)⁻¹ * star (P p.1 p.2) := by
  funext ⟨x, y⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (y, y)]
  · simp [sourceEPR, mul_comm]
  · rintro ⟨u, v⟩ _ hNe
    by_cases hUV : u = v
    · subst v
      have hUY : y ≠ u := fun h => hNe (by simp [h])
      simp [sourceEPR, hUY]
    · simp [sourceEPR, hUV]
  · simp

/-- Measuring the conjugate projector on one half of an EPR pair prepares exactly the
desired projector's unnormalized density on the other half. -/
theorem sourceEPR_remote_prepare {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (P : Matrix Q Q ℂ) (hHermitian : Pᴴ = P) (hProjector : P * P = P) :
    let branch := ((P.map star) ⊗ₖ (1 : Matrix Q Q ℂ)) *ᵥ sourceEPR
    traceExtracted (Matrix.vecMulVec branch (star branch)) =
      (1 / (Fintype.card Q : ℂ)) • P := by
  dsimp only
  rw [sourceEPR_project]
  let c : ℝ := (Real.sqrt (Fintype.card Q : ℝ))⁻¹
  have hCast : (Real.sqrt (Fintype.card Q : ℝ) : ℂ)⁻¹ = (c : ℂ) := by simp [c]
  have hC : (c : ℂ) * (c : ℂ) = 1 / (Fintype.card Q : ℂ) := by
    have hr : c ^ 2 = 1 / (Fintype.card Q : ℝ) := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
    rw [← pow_two, ← Complex.ofReal_pow, hr, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  rw [hCast]
  ext x y
  change (∑ i, ((c : ℂ) * star (P i x)) * star ((c : ℂ) * star (P i y))) =
    (1 / (Fintype.card Q : ℂ)) * P x y
  have hProduct (i : Q) :
      ((c : ℂ) * star (P i x)) * star ((c : ℂ) * star (P i y)) =
        ((c : ℂ) * c) * (star (P i x) * P i y) := by
    rw [star_mul, star_star, show star (c : ℂ) = (c : ℂ) by simp]
    ring
  simp_rw [hProduct, ← Finset.mul_sum, hC]
  have hGram : (∑ i, star (P i x) * P i y) = P x y :=
    congrFun (congrFun (show Pᴴ * P = P by rw [hHermitian, hProjector]) x) y
  rw [hGram]

/-- Each nine-qubit requested preparation has its specified postmeasurement state and
exact uniform outcome mass in the ideal EPR experiment. -/
theorem honestSourceBank_remote_prepare {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    let P := sourceBankState W v
    let branch := ((P.map star) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *ᵥ sourceEPR
    let ρ := traceExtracted (Matrix.vecMulVec branch (star branch))
    ρ = ((2 : ℂ) ^ n)⁻¹ • P ∧ ρ.trace.re = ((2 : ℝ) ^ n)⁻¹ := by
  let P := sourceBankState W v
  have hIdem : P * P = P := by simp only [P, sourceBankState_mul, if_true]
  have hCard : Fintype.card (Qubits n) = 2 ^ n := by simp
  have h := sourceEPR_remote_prepare P (sourceBankState_hermitian W v) hIdem
  simp only [hCard, Nat.cast_pow, Nat.cast_ofNat, one_div] at h
  refine ⟨h, ?_⟩
  rw [h, Matrix.trace_smul, sourceBankState_trace, smul_eq_mul, mul_one]
  have hScale : ((2 : ℂ) ^ n)⁻¹ = Complex.ofReal (((2 : ℝ) ^ n)⁻¹) := by push_cast; rfl
  exact (congrArg Complex.re hScale).trans (Complex.ofReal_re _)

end QSampVerif
