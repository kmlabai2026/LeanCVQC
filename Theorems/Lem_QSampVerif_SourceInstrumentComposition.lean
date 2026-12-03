import Theorems.Lem_QSampVerif_InstrumentFourier

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix MatrixOrder ComplexOrder Kronecker

/-- A finite subnormalized instrument on arbitrary input and output
registers, with its incoherent branch records retained. -/
structure SourceBranchInstrument (A B R : Type*) [Fintype B] [Fintype R] [DecidableEq A] where
  op : R → Matrix B A ℂ
  gram_le : (∑ r, (op r)ᴴ * op r) ≤ 1

namespace SourceBranchInstrument

variable {A B C R S : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype R] [Fintype S]
  [DecidableEq A] [DecidableEq B]

private theorem gram_nonneg (K : Matrix B A ℂ) : 0 ≤ Kᴴ * K :=
  (Matrix.posSemidef_conjTranspose_mul_self K).nonneg

/-- The unnormalized outcome of a complete instrument is subnormalized when
other answers are dropped. -/
def ofAnswerFamily {V : Type*} [Fintype V] (K : V → R → Matrix B A ℂ)
    (hK : IsKrausFamily (fun p : V × R => K p.1 p.2)) (v : V) : SourceBranchInstrument A B R where
  op := K v
  gram_le := by
    classical
    unfold IsKrausFamily at hK
    rw [Fintype.sum_prod_type] at hK
    rw [← hK]
    exact Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun r _ => gram_nonneg (K a r))
      (Finset.mem_univ v)

/-- A classical acceptance predicate discards records without rescaling any
retained branch. -/
def filter (K : SourceBranchInstrument A B R) (accept : R → Bool) : SourceBranchInstrument A B R where
  op r := if accept r then K.op r else 0
  gram_le := by
    refine le_trans (Finset.sum_le_sum ?_) K.gram_le
    intro r _
    cases h : accept r
    · simpa [h] using gram_nonneg (K.op r)
    · simp [h]

/-- A subsequent instrument may depend on the previous record. The full
operator is the chronological product, with both records retained. -/
def thenBranch (K : SourceBranchInstrument A B R) (L : R → SourceBranchInstrument B C S) :
    SourceBranchInstrument A C (R × S) where
  op p := (L p.1).op p.2 * K.op p.1
  gram_le := by
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum (fun r _ => ?_)) K.gram_le
    let T := K.op r
    let D s := (L r).op s
    change (∑ s, (D s * T)ᴴ * (D s * T)) ≤ Tᴴ * T
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc (D _)ᴴ (D _) T]
    rw [← Matrix.sum_mul]
    have hPos := (Matrix.le_iff.mp (L r).gram_le).conjTranspose_mul_mul_same T
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.le_iff, Matrix.mul_assoc, D] using hPos

/-- Summing the chronological products recovers the adaptive channel law
exactly, including all raw-record dependence and the original trace. -/
theorem thenBranch_apply (K : SourceBranchInstrument A B R) (L : R → SourceBranchInstrument B C S)
    (ρ : Matrix A A ℂ) :
    krausApply (thenBranch K L).op ρ = ∑ r, krausApply (L r).op (K.op r * ρ * (K.op r)ᴴ) := by
  simp only [krausApply, thenBranch, Fintype.sum_prod_type, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The same subnormalized operation on data acts on the whole common
register after adjoining an untouched spectator, including entangled inputs. -/
noncomputable def withSpectator {T : Type*} [Fintype T] [DecidableEq T]
    (K : SourceBranchInstrument A B R) : SourceBranchInstrument (T × A) (T × B) R where
  op r := (1 : Matrix T T ℂ) ⊗ₖ K.op r
  gram_le := by
    classical
    let I : Matrix T T ℂ := 1
    have hSum (X : R → Matrix A A ℂ) :
        (∑ r, I ⊗ₖ X r) = I ⊗ₖ (∑ r, X r) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    change (∑ r, (I ⊗ₖ K.op r)ᴴ * (I ⊗ₖ K.op r)) ≤ 1
    simp only [Matrix.conjTranspose_kronecker, show Iᴴ = I by simp [I], ← Matrix.mul_kronecker_mul,
      show I * I = I by simp [I], hSum]
    have h : (I ⊗ₖ (1 - ∑ r, (K.op r)ᴴ * K.op r)).PosSemidef :=
      Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp K.gram_le)
    have hID : (1 : Matrix (T × A) (T × A) ℂ) = I ⊗ₖ 1 := (Matrix.one_kronecker_one).symm
    have hd (M : Matrix A A ℂ) : (1 : Matrix (T × A) (T × A) ℂ) - I ⊗ₖ M = I ⊗ₖ (1 - M) := by
      rw [hID]
      ext x y
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, mul_sub]
    rw [Matrix.le_iff, hd]
    exact h

private theorem spectator_conjugation {T : Type*} [Fintype T] [DecidableEq T]
    (L : Matrix B A ℂ) (ρ : Matrix (T × A) (T × A) ℂ) (u v : T) (x y : B) :
    (((1 : Matrix T T ℂ) ⊗ₖ L) * ρ * ((1 : Matrix T T ℂ) ⊗ₖ L)ᴴ) (u, x) (v, y) =
      (L * Matrix.of (fun a b => ρ (u, a) (v, b)) * Lᴴ) x y := by
  have hLeft (t : T) (a : A) :
      (((1 : Matrix T T ℂ) ⊗ₖ L) * ρ) (u, x) (t, a) = ∑ z : A, L x z * ρ (u, z) (t, a) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp [Matrix.kroneckerMap_apply]
    · intro w _ hw
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw.symm]
    · simp
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · simp only [hLeft, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Matrix.of_apply]
  · intro w _ hw
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw.symm]
  · simp

/-- The spectator extension is exactly the identity tensor the physical
source channel, with all off-diagonal reference blocks preserved. -/
theorem withSpectator_apply {T : Type*} [Fintype T] [DecidableEq T]
    (K : SourceBranchInstrument A B R) (ρ : Matrix (T × A) (T × A) ℂ) :
    krausApply (withSpectator (T := T) K).op ρ = idTensorSuperop (krausApply K.op) ρ := by
  ext ⟨u, x⟩ ⟨v, y⟩
  simp only [withSpectator, idTensorSuperop, Matrix.of_apply, krausApply, Matrix.sum_apply, spectator_conjugation]

/-- The reference mass of any normalized-input instrument remains at most
one through arbitrary record-dependent composition and classical acceptance. -/
theorem fourier_joint_budget {G : Type*} [AddCommGroup G] [Fintype G]
    (K : G → SourceBranchInstrument A B R) (Ω : Matrix A A ℂ)
    (hΩ : Ω.PosSemidef) (hTrace : Ω.trace.re = 1) :
    (∑ r, ∑ χ : AddChar G ℂ, refMass Ω (instrumentFourierCoeff (fun u => (K u).op r) χ)) ≤ 1 :=
  instrumentFourier_joint_budget Ω hΩ hTrace (fun r u => (K u).op r) (fun u => (K u).gram_le)

/-- Each retained answer map sends positive density matrices to positive
density matrices. The same statement applies after adjoining any reference. -/
theorem apply_positive (K : SourceBranchInstrument A B R) (ρ : Matrix A A ℂ)
    (hρ : ρ.PosSemidef) : (krausApply K.op ρ).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun r _ => hρ.mul_mul_conjTranspose_same (K.op r)

/-- The weight of a retained branch is its actual, unnormalized output trace. -/
theorem apply_trace_le (K : SourceBranchInstrument A B R) (ρ : Matrix A A ℂ)
    (hρ : ρ.PosSemidef) : (krausApply K.op ρ).trace.re ≤ ρ.trace.re := by
  simpa only [krausApply, Matrix.trace_sum, Complex.re_sum, refMass] using
    referenceMass_family_le ρ hρ K.op K.gram_le

/-- Keeping all answer outputs of a complete Kraus family preserves trace. -/
theorem complete_sum_trace {V : Type*} [Fintype V] (K : V → R → Matrix B A ℂ)
    (hK : IsKrausFamily (fun p : V × R => K p.1 p.2)) (ρ : Matrix A A ℂ) :
    (∑ v, (krausApply (K v) ρ).trace) = ρ.trace := by
  unfold IsKrausFamily at hK
  rw [Fintype.sum_prod_type] at hK
  simp only [krausApply, Matrix.trace_sum]
  have hTerm (v : V) (r : R) : (K v r * ρ * (K v r)ᴴ).trace = (((K v r)ᴴ * K v r) * ρ).trace := by
    rw [Matrix.trace_mul_comm (K v r * ρ), ← Matrix.mul_assoc]
  simp only [hTerm, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [hK, Matrix.one_mul]

end SourceBranchInstrument
end QSampVerif
