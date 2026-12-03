import Theorems.Lem_QSampVerif_NativeMBQCMeasuredChart
import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

private theorem rightGram_mul {D : Type*} [Fintype D] [DecidableEq D] (A B : Matrix D D ℂ)
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) : (A*B)*(A*B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ, hB, Matrix.one_mul, hA]

private theorem rightGram_tensor {D R : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (A : Matrix D D ℂ) (B : Matrix R R ℂ)
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) : (A ⊗ₖ B)*(A ⊗ₖ B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

private theorem rightGram_pow {D : Type*} [Fintype D] [DecidableEq D] (A : Matrix D D ℂ)
    (hA : A * Aᴴ = 1) (m : ℕ) : A^m*(A^m)ᴴ = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [pow_succ] using rightGram_mul _ _ ih hA

private theorem hadamard_rightGram : hadamard * hadamardᴴ = 1 := by
  have h : hadamardᴴ = hadamard := by
    ext x y
    cases x <;> cases y <;> simp [hadamard, Matrix.conjTranspose_apply]
  rw [h,hadamard_mul_self]

private theorem gateT_rightGram : gateT * gateTᴴ = 1 := by
  have h : eighthRoot * star eighthRoot = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,eighthRoot_norm,one_pow,Complex.ofReal_one]
  dsimp only [eighthRoot] at h
  ext x y
  cases x <;> cases y <;> simp [gateT,Matrix.mul_apply]
  exact h

private theorem controlledZ_rightGram : controlled pauliZ * (controlled pauliZ)ᴴ = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [controlled,pauliZ,Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.mul_apply,Fintype.sum_prod_type]

/-- The inverse of the published horizontal instruction is unitary
before extending it by identities on the remaining ciphertext. -/
theorem mbqcHorizontalKnownUndo_rightGram (δ : ZMod 8) :
    mbqcHorizontalKnownUndo δ * (mbqcHorizontalKnownUndo δ)ᴴ = 1 := by
  unfold mbqcHorizontalKnownUndo
  apply rightGram_mul _ _ controlledZ_rightGram
  apply rightGram_tensor
  · exact rightGram_mul _ _ (rightGram_pow gateT gateT_rightGram _) hadamard_rightGram
  · simp

/-- The local plaintext horizontal gate preserves the full amplitude
before the measured coordinate is read into the private record. -/
theorem mbqcHorizontalKnownTransform_rightGram (γ : ZMod 8) :
    mbqcHorizontalKnownTransform γ * (mbqcHorizontalKnownTransform γ)ᴴ = 1 := by
  unfold mbqcHorizontalKnownTransform
  apply rightGram_mul _ _ _ controlledZ_rightGram
  apply rightGram_tensor
  · exact rightGram_mul _ _ hadamard_rightGram (rightGram_pow gateT gateT_rightGram _)
  · simp

/-- Acting on only the encrypted data preserves its uniform reference
for any fixed spectator density, also for entangled memory later. -/
theorem nativeMeasuredUniformReference_unitary {D R : Type*}
    [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (U : Matrix D D ℂ) (hU : U * Uᴴ = 1) (ρ : Matrix R R ℂ) :
    let E := U ⊗ₖ (1 : Matrix R R ℂ)
    let Ω := nativeMeasuredUniformReference (A := D) ρ
    E * Ω * Eᴴ = Ω := by
  intro E Ω
  unfold E Ω nativeMeasuredUniformReference
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,hU]
  ext ⟨x,r⟩ ⟨y,t⟩
  by_cases hxy : x = y <;> simp [Matrix.smul_apply,hxy]


/-- The known vertical CZ preserves the same uniform reference when the
physical ciphertext operator is changed to account for that round. -/
theorem nativeMBQCVerticalUndo_reference {R : Type*} [Fintype R] [DecidableEq R] (ρ : Matrix R R ℂ) :
    let E := controlled pauliZ ⊗ₖ (1 : Matrix R R ℂ)
    let Ω := nativeMeasuredUniformReference (A := Bool × Bool) ρ
    E * Ω * Eᴴ = Ω :=
  nativeMeasuredUniformReference_unitary _ controlledZ_rightGram ρ

/-- Inverting the public terminal correction preserves the reference on
the encrypted output and every retained auxiliary state. -/
theorem nativeMBQCDowngradeUndo_reference {R : Type*} [Fintype R] [DecidableEq R]
    (τ : ZMod 4) (ρ : Matrix R R ℂ) :
    let E := (gateT ^ (-(τ.val : ZMod 8)).val) ⊗ₖ (1 : Matrix R R ℂ)
    let Ω := nativeMeasuredUniformReference (A := Bool) ρ
    E * Ω * Eᴴ = Ω :=
  nativeMeasuredUniformReference_unitary _ (rightGram_pow gateT gateT_rightGram _) ρ

/-- The public inverse at a measured horizontal edge preserves precisely
the uniform reference after changing to its native binary chart. -/
theorem nativeMBQCHorizontalUndo_reference {R : Type*} [Fintype R] [DecidableEq R]
    (δ : ZMod 8) (ρ : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let E := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let Ω := (nativeMeasuredUniformReference (A := Bool × Bool) ρ).submatrix chart chart
    E * Ω * Eᴴ = Ω := by
  intro chart E Ω
  have h := nativeMeasuredUniformReference_unitary (mbqcHorizontalKnownUndo δ)
    (mbqcHorizontalKnownUndo_rightGram δ) ρ
  dsimp only at h
  unfold E Ω
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,h]

private abbrev W := Fin 1 → ZMod 2

/-- The binary measured chart restores one maximally mixed input qubit
to the surviving maximally mixed successor, with exactly the same
normalization as the chronological reference. -/
theorem nativeMBQCMeasuredChart_uniformReference {R : Type*} [Fintype R] (ρ : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    (nativeMeasuredUniformReference (A := Bool × Bool) ρ).submatrix chart chart =
      (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ nativeMeasuredUniformReference (A := Bool) ρ := by
  exact (nativeMeasuredUniformReference_split nativeMBQCMeasuredPair ρ).symm


/-- The horizontal inverse therefore preserves the exact prior reference
required by a genuinely consumed measured row. -/
theorem nativeMBQCHorizontalUndo_measuredReference {R : Type*} [Fintype R] [DecidableEq R]
    (δ : ZMod 8) (ρ : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let E := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let Ω := (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ nativeMeasuredUniformReference (A := Bool) ρ
    E * Ω * Eᴴ = Ω := by
  intro chart E Ω
  have h := nativeMBQCHorizontalUndo_reference δ ρ
  dsimp only at h
  rw [nativeMBQCMeasuredChart_uniformReference] at h
  exact h

end

end QSampVerif.NativeFixedTranscript
