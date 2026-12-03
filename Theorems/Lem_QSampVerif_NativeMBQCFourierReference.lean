import Theorems.Lem_QSampVerif_NativeMBQCMeasuredFourier
import Theorems.Lem_QSampVerif_NativeMBQCReferenceInterleave
import Theorems.Lem_QSampVerif_NativeMBQCUndoReference

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- The Fourier Pauli has exact unit Gram in the native measurement chart. -/
theorem nativeMBQCAnglePauli_rightGram (ν : ZMod 8) (e : Bool) :
    nativeMBQCAnglePauli ν e * (nativeMBQCAnglePauli ν e)ᴴ = (1 : Matrix W W ℂ) := by
  have h : anglePauli ν e * (anglePauli ν e)ᴴ = 1 := mul_eq_one_comm.mp (anglePauli_unitary ν e)
  unfold nativeMBQCAnglePauli
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h,Matrix.submatrix_one_equiv]

/-- The measured-coordinate Pauli can be included in the carried
ciphertext operator without spending reference mass, even when the
surviving coordinates are entangled. -/
theorem nativeMBQCAnglePauli_reference {R : Type*} [Fintype R] [DecidableEq R]
    (ν : ZMod 8) (e : Bool) (ρ : Matrix R R ℂ) :
    let Q := nativeMBQCAnglePauli ν e ⊗ₖ (1 : Matrix R R ℂ)
    let Ω := nativeMeasuredUniformReference (A := W) ρ
    Q * Ω * Qᴴ = Ω :=
  nativeMeasuredUniformReference_unitary _ (nativeMBQCAnglePauli_rightGram ν e) ρ

/-- For each fixed Fourier refinement, summing every original raw and
measured-Pauli outcome preserves the same incoming reference. The
private Fourier coefficient belongs to the local factor. -/
theorem nativeMBQCHorizontalFourier_reference {n : ℕ} {A R : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] (s : RoundStep n) (cap : ℕ) (physical : W × A ≃ Qubits n)
    (ν δ : ZMod 8) (e : Bool) (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ρ : Matrix R R ℂ) :
    let msg := List.ofFn (MBQCPadWord.phaseBits δ)
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let Q := nativeMBQCAnglePauli ν e ⊗ₖ (1 : Matrix (Bool × R) (Bool × R) ℂ)
    let Ω := nativeMeasuredUniformReference (A := Bool) ρ
    (∑ q : W × W, ∑ a : Qubits s.outW.length,
      refMass Ω (nativeMBQCPauliRawBranch s cap msg physical (K * V * Q) q a)) =
        refMass (nativeMeasuredUniformReference (A := W) Ω) K := by
  intro msg chart V Q Ω
  let prior := (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ Ω
  have hPrior : nativeMeasuredUniformReference (A := W) Ω = prior := by
    unfold nativeMeasuredUniformReference prior
    ext ⟨w,x⟩ ⟨v,y⟩
    by_cases h : w = v <;> simp [Matrix.smul_apply,h]
  have hQ := nativeMBQCAnglePauli_reference ν e Ω
  dsimp only at hQ
  rw [hPrior] at hQ
  have hU : (V*Q)*prior*(V*Q)ᴴ = prior := by
    rw [Matrix.conjTranspose_mul]
    have hE : (V * Q) * prior * (Qᴴ * Vᴴ) = V * (Q * prior * Qᴴ) * Vᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hE]
    change V * (Q * prior * Qᴴ) * Vᴴ = prior
    rw [show Q*prior*Qᴴ = prior from hQ]
    exact nativeMBQCHorizontalUndo_measuredReference δ ρ
  have h := nativeMBQCMeasuredRaw_reference s cap msg physical (Equiv.refl (W × (Bool × R))) K (V*Q) Ω
    (by simpa only [Equiv.refl_symm,Equiv.coe_refl,Matrix.submatrix_id_id] using hU)
  simpa only [Equiv.refl_symm,Equiv.coe_refl,Matrix.submatrix_id_id,← Matrix.mul_assoc,hPrior] using h

private theorem bornWeight_of_leftGram {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℂ) (hM : Mᴴ * M = 1) (u : A → ℂ) :
    bornWeight (M *ᵥ u) = bornWeight u := by
  change (∑ x, ‖(M *ᵥ u) x‖ ^ 2) = ∑ x, ‖u x‖ ^ 2
  rw [← refMass_ket,refMass,Matrix.trace_mul_cycle,hM,Matrix.one_mul]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.re_sum,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

/-- The local faulty input remains subnormalized after the prescribed
horizontal unitary, the selected Fourier Pauli, and its exact angle
coefficient. No normalization of the input branch is required. -/
theorem bornWeight_nativeMBQCHorizontalFourier_le {R : Type*} [Fintype R] [DecidableEq R]
    (ν γ δ : ZMod 8) (e : Bool) (u : W × (Bool × R) → ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let U := (mbqcHorizontalKnownTransform γ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let Q := nativeMBQCAnglePauli ν e ⊗ₖ (1 : Matrix (Bool × R) (Bool × R) ℂ)
    bornWeight (nativeMBQCAngleCoefficient ν γ δ e • ((Q * U) *ᵥ u)) ≤ bornWeight u := by
  intro chart U Q
  have hU : U * Uᴴ = 1 := by
    unfold U
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,mbqcHorizontalKnownTransform_rightGram,
      Matrix.one_mul,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
  have hQ : Q * Qᴴ = 1 := by
    unfold Q
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      nativeMBQCAnglePauli_rightGram,Matrix.one_mul,Matrix.one_kronecker_one]
  have hGram : (Q*U)ᴴ*(Q*U) = 1 := by
    apply mul_eq_one_comm.mp
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,hU,Matrix.one_mul,hQ]
  have hNorm := bornWeight_of_leftGram (Q*U) hGram u
  rw [← hNorm]
  simp only [bornWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_of_le_one_left (by positivity)
  nlinarith [norm_nonneg (nativeMBQCAngleCoefficient ν γ δ e),norm_nativeMBQCAngleCoefficient_le_one ν γ δ e]

end

end QSampVerif.NativeFixedTranscript
