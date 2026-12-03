import Theorems.Lem_QSampVerif_MeasurementFeedback
import Theorems.Lem_QSampVerif_PreparationComposition
import Theorems.Lem_QSampVerif_IdealSource
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker Classical

noncomputable section

/-- The copy's private decoded record retains an unnormalized amplitude for
all passing outcomes, in a common basis shared across Fourier contributions. -/
def decodedCopyVector {D A : Type*} (pass : D → Bool) (branch : D → A → ℂ) : D × A → ℂ :=
  fun p => if pass p.1 then branch p.1 p.2 else 0

theorem bornWeight_decodedCopyVector {D A : Type*} [Fintype D] [Fintype A]
    (pass : D → Bool) (branch : D → A → ℂ) :
    bornWeight (decodedCopyVector pass branch) = ∑ d, (if pass d then bornWeight (branch d) else 0) := by
  rw [bornWeight, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  cases h : pass d <;> simp [decodedCopyVector,h,bornWeight]

/-- The decoded record is traced with the same outcome on both sides of
each cross term. A phase specific to a contribution remains in its branch. -/
theorem traceExtracted_decodedCopyVector_cross {D A : Type*} [Fintype D]
    (pass : D → Bool) (a b : D → A → ℂ) :
    traceExtracted (Matrix.vecMulVec (decodedCopyVector pass a) (star (decodedCopyVector pass b))) =
      ∑ d, if pass d then Matrix.vecMulVec (a d) (star (b d)) else 0 := by
  ext x y
  simp only [traceExtracted, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro d _
  cases h : pass d <;> simp [decodedCopyVector,h,Matrix.vecMulVec_apply]

/-- Coherent private records are kept copy by copy. For each copy's decoded
record the same pass predicate is used on both sides of the expansion. -/
theorem traceExtracted_copywise_decodedCopyVector_cross {I : Type*} [Fintype I]
    {D A : I → Type*} [∀ i,Fintype (D i)]
    (pass : ∀ i, D i → Bool) (a b : ∀ i, D i → A i → ℂ) :
    let u (x : (∀ i, D i) × (∀ i, A i)) := ∏ i, decodedCopyVector (pass i) (a i) (x.1 i,x.2 i)
    let v (x : (∀ i, D i) × (∀ i, A i)) := ∏ i, decodedCopyVector (pass i) (b i) (x.1 i,x.2 i)
    traceExtracted (Matrix.vecMulVec u (star v)) = Matrix.of (fun x y =>
      ∏ i, (∑ d, if pass i d then a i d (x i) * star (b i d (y i)) else 0)) := by
  classical
  dsimp only
  ext x y
  simp only [traceExtracted, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.prod_congr rfl
  intro i _
  cases h : pass i (d i) <;> simp [decodedCopyVector,h]

private abbrev BitWord := Fin 1 → ZMod 2

/-- The measured Pauli is indexed by its binary X and Z labels, with the
convention used for the native measured-register coefficients. The decoded
feedback stays entirely in the local copy. -/
def teleportCopyBranch {R : Type*} (q : BitWord × BitWord) (ψ : BitWord × (Bool × R) → ℂ)
    (d : BitWord) (p : Bool × R) : ℂ :=
  PauliBinary.sign (q.2 ⬝ᵥ (d + q.1)) *
    ψ (d + q.1, (xor p.1 (decide (d 0 = 1)), p.2))

private theorem norm_teleportCopyBranch {R : Type*} (q : BitWord × BitWord) (ψ : BitWord × (Bool × R) → ℂ)
    (d : BitWord) (p : Bool × R) :
    ‖teleportCopyBranch q ψ d p‖ = ‖ψ (d + q.1, (xor p.1 (decide (d 0 = 1)), p.2))‖ := by
  simp only [teleportCopyBranch, norm_mul]
  have h : ‖PauliBinary.sign (q.2 ⬝ᵥ (d+q.1))‖ = 1 := by
    generalize q.2 ⬝ᵥ (d+q.1) = bit
    by_cases h : bit = 0 <;> simp [PauliBinary.sign,h]
  rw [h, one_mul]

private def teleportCopyEquiv (R : Type*) (q : BitWord × BitWord) :
    (BitWord × (Bool × R)) ≃ (BitWord × (Bool × R)) where
  toFun p := (p.1 + q.1,(xor p.2.1 (decide (p.1 0 = 1)), p.2.2))
  invFun p := (p.1 - q.1,(xor p.2.1 (decide ((p.1-q.1) 0 = 1)), p.2.2))
  left_inv := by
    rintro ⟨d,b,r⟩
    simp only [add_sub_cancel_right]
    cases b <;> cases (decide (d 0 = 1)) <;> rfl
  right_inv := by
    rintro ⟨d,b,r⟩
    simp only [sub_add_cancel]
    cases b <;> cases (decide ((d-q.1) 0 = 1)) <;> rfl

/-- Measurement, Pauli insertion and feedback have unit total weight; the
trap check can only remove terms. There is no conditioning on a successful
measurement or trap event in this local norm bound. -/
theorem bornWeight_teleportCopyRecord_le {R : Type*} [Fintype R] (q : BitWord × BitWord)
    (ψ : BitWord × (Bool × R) → ℂ) (pass : BitWord → Bool) :
    bornWeight (decodedCopyVector pass (teleportCopyBranch q ψ)) ≤ bornWeight ψ := by
  rw [bornWeight, bornWeight]
  calc
    _ ≤ ∑ p : BitWord × (Bool × R), ‖teleportCopyBranch q ψ p.1 p.2‖ ^ 2 := by
      apply Finset.sum_le_sum
      rintro ⟨d,p⟩ _
      cases h : pass d <;> simp [decodedCopyVector,h]
    _ = _ := by
      simp_rw [norm_teleportCopyBranch]
      exact (teleportCopyEquiv R q).sum_comp (fun p => ‖ψ p‖ ^ 2)


/-- The same unnormalized local copy vector satisfies the Hilbert norm
hypothesis of the accepted cross-term comparison. -/
theorem norm_teleportCopyRecord_le {R : Type*} [Fintype R] (q : BitWord × BitWord)
    (ψ : BitWord × (Bool × R) → ℂ) (hψ : bornWeight ψ ≤ 1) (pass : BitWord → Bool) :
    ‖WithLp.toLp 2 (decodedCopyVector pass (teleportCopyBranch q ψ))‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (bornWeight (decodedCopyVector pass (teleportCopyBranch q ψ))) ≤ 1
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  exact (bornWeight_teleportCopyRecord_le q ψ pass).trans hψ

/-- A matrix on the live output may be pushed through the private-record
trace. The former plaintext decoded record is never supplied to the attack. -/
theorem traceExtracted_decodedCopyVector_apply_cross {D A B : Type*} [Fintype D] [Fintype A]
    (pass : D → Bool) (a b : D → A → ℂ) (K L : Matrix B A ℂ) :
    traceExtracted (Matrix.vecMulVec (decodedCopyVector pass fun d => K *ᵥ a d)
        (star (decodedCopyVector pass fun d => L *ᵥ b d))) =
      K * traceExtracted (Matrix.vecMulVec (decodedCopyVector pass a) (star (decodedCopyVector pass b))) * Lᴴ := by
  rw [traceExtracted_decodedCopyVector_cross,traceExtracted_decodedCopyVector_cross,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  cases pass d <;> simp [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

private theorem teleportFeedback_mulVec {R : Type*} [Fintype R] [DecidableEq R]
    (d : BitWord) (ψ : Bool × R → ℂ) (p : Bool × R) :
    (((pauliX ^ (d 0).val) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) p =
      ψ (xor p.1 (decide (d 0 = 1)),p.2) := by
  obtain hd | hd := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (d 0)
  · simp [hd]
  · rcases p with ⟨b,r⟩
    cases b <;> simp [hd,ZMod.val_one,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      pauliX,Matrix.one_apply]

theorem identity_kronecker_mulVec_fiber {D A : Type*} [Fintype D] [DecidableEq D] [Fintype A]
    (M : Matrix A A ℂ) (ψ : D × A → ℂ) (d : D) (p : A) :
    (((1 : Matrix D D ℂ) ⊗ₖ M) *ᵥ ψ) (d,p) = (M *ᵥ fun x => ψ (d,x)) p := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem retainedDecodedPauliBranch_mulVec {A B : Type*} [Fintype A]
    (C : BitWord × BitWord → Matrix B A ℂ) (y : BitWord) (q : BitWord × BitWord)
    (ψ : BitWord × A → ℂ) :
    Distillation.retainedDecodedPauliBranch C y q *ᵥ ψ =
      PauliBinary.sign (q.2 ⬝ᵥ (y+q.1)) • (C q *ᵥ fun p => ψ (y+q.1,p)) := by
  funext r
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Distillation.retainedDecodedPauliBranch,
    Matrix.of_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single (y+q.1)]
  · simp [Finset.mul_sum,mul_assoc]
  · intro d _ hd
    simp [hd]
  · simp

/-- The measured Pauli coefficient acts on the output ciphertext and live
memory. The decoded output's X correction acts before the surviving pad,
on the local plaintext branch that will carry the private decoded record. -/
theorem teleportation_pauliBranch_factor {R B : Type*} [Fintype R] [DecidableEq R]
    (C : BitWord × BitWord → Matrix B (Bool × R) ℂ) (ψ : BitWord × (Bool × R) → ℂ)
    (s : ZMod 2) (a : ZMod 8) (otherPad : Matrix R R ℂ) (d : BitWord) (q : BitWord × BitWord) :
    let lift := (1 : Matrix BitWord BitWord ℂ) ⊗ₖ ((padXT s a * pauliX ^ (d 0).val) ⊗ₖ otherPad)
    Distillation.retainedDecodedPauliBranch C d q *ᵥ (lift *ᵥ ψ) =
      (C q * (padXT s a ⊗ₖ otherPad)) *ᵥ teleportCopyBranch q ψ d := by
  dsimp only
  rw [retainedDecodedPauliBranch_mulVec]
  simp_rw [identity_kronecker_mulVec_fiber]
  rw [show ((padXT s a * pauliX ^ (d 0).val) ⊗ₖ otherPad) =
      (padXT s a ⊗ₖ otherPad) * ((pauliX ^ (d 0).val) ⊗ₖ (1 : Matrix R R ℂ)) by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mulVec_mulVec (M := padXT s a ⊗ₖ otherPad)]
  have hFeedback : (((pauliX ^ (d 0).val) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ fun x => ψ (d+q.1,x)) =
      fun p => ψ (d+q.1,(xor p.1 (decide (d 0 = 1)),p.2)) :=
    funext (teleportFeedback_mulVec d (fun x => ψ (d+q.1,x)))
  rw [hFeedback, Matrix.mulVec_mulVec]
  change _ = (C q * (padXT s a ⊗ₖ otherPad)) *ᵥ (PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) •
    fun p => ψ (d+q.1,(xor p.1 (decide (d 0 = 1)),p.2)))
  rw [Matrix.mulVec_smul]

/-- The actual original-mask teleported measurement, with the inverse
surviving-key update, equals the partial trace of the factored private
record vectors. The common ciphertext operators retain the raw report. -/
theorem teleportation_retainedReport_copyRecord_cross {R B : Type*} [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B]
    (M N : Matrix (BitWord × B) (BitWord × (Bool × R)) ℂ)
    (ψ φ : BitWord × (Bool × R) → ℂ) (s : ZMod 2) (a : ZMod 8) (otherPad : Matrix R R ℂ)
    (pass : BitWord → Bool) :
    let accepted := Finset.univ.filter (fun d => pass d)
    let oldPad (d : BitWord) := (1 : Matrix BitWord BitWord ℂ) ⊗ₖ (survivingPadBeforeFeedback s (d 0) a ⊗ₖ otherPad)
    let raw D d p := (Distillation.retainedPaddedBranch D d p * oldPad d)
    let L q := Distillation.measuredPauliCoeff M q * (padXT s a ⊗ₖ otherPad)
    let K q := Distillation.measuredPauliCoeff N q * (padXT s a ⊗ₖ otherPad)
    let u q := decodedCopyVector pass (fun d => L q *ᵥ teleportCopyBranch q ψ d)
    let v q := decodedCopyVector pass (fun d => K q *ᵥ teleportCopyBranch q φ d)
    (Fintype.card (BitWord × BitWord) : ℂ)⁻¹ • (∑ p : BitWord × BitWord, ∑ d ∈ accepted,
      Matrix.vecMulVec (raw M d p *ᵥ ψ) (star (raw N d p *ᵥ φ))) =
      ∑ q : BitWord × BitWord, traceExtracted (Matrix.vecMulVec (u q) (star (v q))) := by
  have h := teleportation_retainedReport_cross M N (Matrix.vecMulVec ψ (star φ)) s a otherPad
    (Finset.univ.filter (fun d => pass d))
  dsimp only at h ⊢
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  simp only [traceExtracted_decodedCopyVector_cross, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, teleportation_pauliBranch_factor,
      teleportation_pauliBranch_factor]
  · rfl

end

end QSampVerif
