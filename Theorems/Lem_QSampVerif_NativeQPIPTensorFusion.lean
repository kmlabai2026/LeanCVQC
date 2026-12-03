import Theorems.Lem_QSampVerif_NativeQPIPTensorAcceptance
import Theorems.Lem_QSampVerif_CompiledCHSHKeyExperiment

set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical Kronecker

noncomputable section

/-- Computational coordinates of a ciphertext operator, with the input
column carried in its own register. -/
def ciphertextCoefficients {A B : Type*} (K : Matrix B A ℂ) : (B × A) → ℂ :=
  fun x => K x.1 x.2

/-- Match the input column of the ciphertext operator with the prepared
ciphertext coordinate. The preparation record is carried untouched. -/
def ciphertextFusion (A B E : Type*) : Matrix (B × E) ((A × E) × (B × A)) ℂ :=
  Matrix.of fun out x => if x.2 = (out.1, x.1.1) ∧ x.1.2 = out.2 then 1 else 0

/-- The reshaped matrix acts on exactly the live ciphertext register.
This represents a local operation even for entangled preparation records. -/
theorem ciphertextFusion_mulVec {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    (K : Matrix B A ℂ) (u : (A × E) → ℂ) :
    ciphertextFusion A B E *ᵥ (fun x => u x.1 * ciphertextCoefficients K x.2) =
      (K ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ u := by
  funext out
  simp only [Matrix.mulVec, dotProduct, ciphertextFusion, Matrix.of_apply, ciphertextCoefficients]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  rintro ⟨a, e⟩ _
  rcases out with ⟨b, f⟩
  by_cases he : e = f
  · subst e
    simp [mul_comm]
  · have hd : f ≠ e := Ne.symm he
    simp [hd, he]

private theorem tensorDyad {A B : Type*} (u v : A → ℂ) (x y : B → ℂ) :
    (Matrix.vecMulVec u (star v) ⊗ₖ Matrix.vecMulVec x (star y)) =
      Matrix.vecMulVec (fun z => u z.1 * x z.2) (star (fun z => v z.1 * y z.2)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
  ring

/-- The tensor representation used for the physical suffix is exactly the
coherent ciphertext attack on both sides of a prepared cross term. -/
theorem ciphertextFusion_cross {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    (K L : Matrix B A ℂ) (u v : (A × E) → ℂ) :
    nativeTensorDensity (ciphertextFusion A B E) (Matrix.vecMulVec u (star v))
      (Matrix.vecMulVec (ciphertextCoefficients K) (star (ciphertextCoefficients L))) =
      Matrix.vecMulVec ((K ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ u) (star ((L ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v)) := by
  rw [nativeTensorDensity, tensorDyad, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    ciphertextFusion_mulVec, ciphertextFusion_mulVec]

/-- The reference mass of the ciphertext attack is the squared norm of
its coefficient vector on the same normalized reference support. -/
theorem ciphertextCoefficients_reference_bornWeight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (F : Matrix A A ℂ) (K : Matrix B A ℂ) :
    bornWeight (ciphertextCoefficients (K * Fᴴ)) = refMass (Fᴴ * F) K := by
  let G := K * Fᴴ
  have hTrace : bornWeight (ciphertextCoefficients G) = (G * Gᴴ).trace.re := by
    simp only [bornWeight, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum, ciphertextCoefficients]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hTrace, refMass]
  simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
/-- The auxiliary ket stays fixed on every ciphertext input coordinate. -/
def ciphertextAuxAttach (A : Type*) [DecidableEq A] {R : Type*} (aux : R → ℂ) : Matrix (A × R) A ℂ :=
  Matrix.of fun x a => if x.1 = a then aux x.2 else 0

theorem ciphertextAuxAttach_gram {A R : Type*} [Fintype A] [DecidableEq A] (aux : R → ℂ) :
    ciphertextAuxAttach A aux * (ciphertextAuxAttach A aux)ᴴ =
      (1 : Matrix A A ℂ) ⊗ₖ Matrix.vecMulVec aux (star aux) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ciphertextAuxAttach, Matrix.of_apply,
    Matrix.kronecker_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst b
      simp
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']
  · intro i _ hi
    rw [if_neg (Ne.symm hi), zero_mul]
  · simp

/-- The vectorized ciphertext attack has the same mass as its Section 13
reference state. This normalization retains the physical auxiliary state
and the exact dimension of the maximally mixed encrypted input. -/
theorem ciphertextCoefficients_aux_reference {A B R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype R]
    (K : Matrix B (A × R) ℂ) (aux : R → ℂ) :
    let η := (Fintype.card A : ℝ)⁻¹
    bornWeight (((Real.sqrt η : ℝ) : ℂ) • ciphertextCoefficients (K * ciphertextAuxAttach A aux)) =
      refMass ((((η : ℂ) • (1 : Matrix A A ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux))) K := by
  let η := (Fintype.card A : ℝ)⁻¹
  dsimp only
  have hη : 0 ≤ η := by unfold η; positivity
  change bornWeight (((Real.sqrt η : ℝ) : ℂ) • ciphertextCoefficients (K * ciphertextAuxAttach A aux)) = _
  rw [bornWeight_scaleSqrt η hη, Matrix.smul_kronecker, refMass_realScale]
  congr 1
  rw [← ciphertextAuxAttach_gram]
  let G := K * ciphertextAuxAttach A aux
  let F : Matrix A A ℂ := 1
  have h := ciphertextCoefficients_reference_bornWeight F G
  simp only [F, Matrix.conjTranspose_one, Matrix.mul_one] at h
  rw [h, refMass, refMass]
  simp only [G, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.one_mul]

private theorem scaledCiphertextFusion_mulVec {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    (η : ℝ) (hη : 0 < η) (K : Matrix B A ℂ) (u : (A × E) → ℂ) :
    let w : ℂ := Real.sqrt η
    (w⁻¹ • ciphertextFusion A B E) *ᵥ (fun x => u x.1 * ((w • ciphertextCoefficients K) x.2)) =
      (K ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ u := by
  dsimp only
  let w : ℂ := Real.sqrt η
  have hW : w ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hη).ne'
  have hScale : (fun x : (A × E) × (B × A) => u x.1 * ((w • ciphertextCoefficients K) x.2)) =
      w • (fun x : (A × E) × (B × A) => u x.1 * ciphertextCoefficients K x.2) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hScale, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hW,
    one_smul, ciphertextFusion_mulVec]

/-- The physical coefficient normalization costs no factor in the final
accepted comparison. The inverse weighting in the fixed fusion matrix
restores the exact amplitude after an arbitrary ciphertext attack. -/
theorem nativeAcceptedOnTensor_ciphertext_cross {O A B E R : Type*} [DecidableEq O]
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [Fintype E] [DecidableEq E] [Fintype R]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (place : Matrix (Qubits P.n) (B × E) ℂ) (K L : Matrix B (A × R) ℂ) (aux : R → ℂ) (u v : (A × E) → ℂ) :
    let η := (Fintype.card A : ℝ)⁻¹
    let w : ℂ := Real.sqrt η
    let embed := ciphertextAuxAttach A aux
    let qK := w • ciphertextCoefficients (K * embed)
    let qL := w • ciphertextCoefficients (L * embed)
    let fuse := place * (w⁻¹ • ciphertextFusion A B E)
    let zK := place *ᵥ (((K * embed) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ u)
    let zL := place *ᵥ (((L * embed) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v)
    nativeAcceptedOnTensor P next output start rounds history fuse
      (Matrix.vecMulVec u (star v)) (Matrix.vecMulVec qK (star qL)) =
      nativeAcceptedOutput P next output start rounds history (Matrix.vecMulVec zK (star zL)) := by
  dsimp only
  let η := (Fintype.card A : ℝ)⁻¹
  have hη : 0 < η := by unfold η; positivity
  rw [nativeAcceptedOnTensor_apply, nativeTensorDensity, tensorDyad, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    scaledCiphertextFusion_mulVec η hη, scaledCiphertextFusion_mulVec η hη]


end

end QSampVerif.NativeFixedTranscript
