import Theorems.Lem_QSampVerif_PauliReference
import Theorems.Lem_QSampVerif_InstrumentFourier
import Solutions.Sol_QSampVerif_lemma_13_11

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexOrder

/-- The one-qubit terms of the signed transpose expansion, in I/X/Y/Z order. -/
def orientationPauli (p : Fin 4) : Matrix Bool Bool ℂ := ![1, pauliX, pauliY, pauliZ] p

def orientationPauliSign (p : Fin 4) : ℂ := if p = 2 then -1 else 1

theorem orientationPauli_hermitian (p : Fin 4) : (orientationPauli p)ᴴ = orientationPauli p := by
  fin_cases p <;> ext x y <;> cases x <;> cases y <;>
    simp [orientationPauli, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

theorem orientationPauli_unitary (p : Fin 4) : orientationPauli p * (orientationPauli p)ᴴ = 1 := by
  rw [orientationPauli_hermitian]
  fin_cases p <;> ext x y <;> cases x <;> cases y <;>
    simp [orientationPauli, pauliX, pauliY, pauliZ, Matrix.mul_apply]

/-- The local signed transpose uses uniform Pauli samples with coefficient two. -/
theorem orientationPauli_transpose (X : Matrix Bool Bool ℂ) :
    Xᵀ = ((2 : ℂ) * (1 / 4)) •
      ∑ p : Fin 4, orientationPauliSign p • (orientationPauli p * X * (orientationPauli p)ᴴ) := by
  rw [transpose_eq_pauli_conjugations]
  have h : (2 : ℂ) * (1 / 4) = 1 / 2 := by norm_num
  rw [h]
  congr 1
  rw [Fin.sum_univ_four]
  simp only [orientationPauli_hermitian]
  change X + pauliX * X * pauliX - pauliY * X * pauliY + pauliZ * X * pauliZ =
    (1 : ℂ) • ((1 : Matrix Bool Bool ℂ) * X * 1) + (1 : ℂ) • (pauliX * X * pauliX) +
      (-1 : ℂ) • (pauliY * X * pauliY) + (1 : ℂ) • (pauliZ * X * pauliZ)
  simp only [one_smul, neg_one_smul, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]

/-- A choice of one Pauli for each supplied computation qubit. -/
def orientationPauliProduct {I : Type*} [Fintype I] (q : I → Fin 4) : Matrix (I → Bool) (I → Bool) ℂ :=
  Matrix.of fun x y => ∏ i, orientationPauli (q i) (x i) (y i)

/-- Independent computation preparations arranged in the public site order. -/
noncomputable def orientationProduct {I : Type*} [Fintype I] (A : I → Matrix Bool Bool ℂ) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

private theorem orientationProduct_mul {I : Type*} [Fintype I] [DecidableEq I]
    (A B : I → Matrix Bool Bool ℂ) :
    orientationProduct A * orientationProduct B = orientationProduct (fun i => A i * B i) := by
  ext x y
  let term (i : I) (b : Bool) := A i (x i) b * B i b (y i)
  simp only [orientationProduct, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  change (∑ z : I → Bool, ∏ i, term i (z i)) = ∏ i, ∑ b : Bool, term i b
  rw [Fintype.prod_sum]

private theorem orientationProduct_adjoint {I : Type*} [Fintype I] (A : I → Matrix Bool Bool ℂ) :
    (orientationProduct A)ᴴ = orientationProduct (fun i => (A i)ᴴ) := by
  ext x y
  simp only [orientationProduct, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]

/-- The sampled Pauli is a ciphertext operation on the whole supplied
register, with no extra operation on the reference memory. -/
theorem orientationPauliProduct_conjugation {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → Fin 4) (A : I → Matrix Bool Bool ℂ) :
    orientationPauliProduct q * orientationProduct A * (orientationPauliProduct q)ᴴ =
      orientationProduct (fun i => orientationPauli (q i) * A i * (orientationPauli (q i))ᴴ) := by
  change orientationProduct (fun i => orientationPauli (q i)) * orientationProduct A *
    (orientationProduct (fun i => orientationPauli (q i)))ᴴ = _
  rw [orientationProduct_adjoint, orientationProduct_mul, orientationProduct_mul]

/-- The ordered quantum factors of the pre-existing majority input stay
fixed when transposition is resolved into a finite independent Pauli choice. -/
theorem minorityOrientation_signed_tensor {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (A : I → Matrix Bool Bool ℂ) :
    orientationProduct (fun i => if i ∈ U then (A i)ᵀ else A i) =
      (1 / 2 : ℂ)^U.card • ∑ q : U → Fin 4, (∏ i : U, orientationPauliSign (q i)) •
        orientationProduct fun i => if h : i ∈ U then
          orientationPauli (q ⟨i, h⟩) * A i * (orientationPauli (q ⟨i, h⟩))ᴴ else A i := by
  ext x y
  let a i := A i (x i) (y i)
  let p (i : U) (q : Fin 4) := (orientationPauli q * A i * (orientationPauli q)ᴴ) (x i) (y i)
  let residue := ∏ i ∈ Finset.univ \ U, a i
  have hLocal (i : U) : (A i)ᵀ (x i) (y i) = (1 / 2 : ℂ) * ∑ q : Fin 4, orientationPauliSign q * p i q := by
    have h := congrArg (fun M : Matrix Bool Bool ℂ => M (x i) (y i)) (orientationPauli_transpose (A i))
    simpa only [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, p] using h
  have hProd (f : I → Matrix Bool Bool ℂ) (hOutside : ∀ i, i ∉ U → f i = A i) :
      orientationProduct f x y = residue * ∏ i : U, f i (x i) (y i) := by
    let g (i : I) : ℂ := f i (x i) (y i)
    change (∏ i, g i) = residue * ∏ i : U, g i
    rw [Finset.prod_coe_sort, ← Finset.prod_sdiff (Finset.subset_univ U)]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact congrArg (fun M : Matrix Bool Bool ℂ => M (x i) (y i)) (hOutside i (Finset.mem_sdiff.mp hi).2)
  rw [hProd _ (fun i hi => if_neg hi)]
  simp only [if_pos, Subtype.property, hLocal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [Fintype.prod_sum, Finset.mul_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [hProd _ (fun i hi => dif_neg hi)]
  simp only [dif_pos, Subtype.property, Finset.prod_mul_distrib, p]
  ring

private theorem minority_padding_scalar (t m : ℕ) (hm : m ≤ t) :
    (2 : ℂ)^t * ((4 : ℂ)^t)⁻¹ * ((2 : ℂ)^m / (2 : ℂ)^t * (4 : ℂ)^(t - m)) = (1 / 2 : ℂ)^m := by
  have ht : (4 : ℂ)^t = 4^m * 4^(t - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
  calc
    _ = (2 : ℂ)^m * (4 : ℂ)^(t - m) / 4^t := by field_simp
    _ = (2 : ℂ)^m / 4^m := by rw [ht]; field_simp
    _ = _ := by rw [← div_pow]; norm_num

/-- Unused independent Pauli samples can be retained as padding. For every
branch the fixed outside factor is `2^t`; its individual mass scale is
`2^|U| / 2^t`, precisely the factor absorbed by the Kraus operators. -/
theorem minorityOrientation_padded_tensor {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℕ) (U : Finset I) (ht : U.card ≤ t) (A : I → Matrix Bool Bool ℂ) :
    let term (q : U → Fin 4) := (∏ i : U, orientationPauliSign (q i)) •
      orientationProduct (fun i => if h : i ∈ U then
        orientationPauli (q ⟨i, h⟩) * A i * (orientationPauli (q ⟨i, h⟩))ᴴ else A i)
    orientationProduct (fun i => if i ∈ U then (A i)ᵀ else A i) =
      (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ q : (U → Fin 4) × (Fin (t - U.card) → Fin 4),
        ((2 : ℂ)^U.card / (2 : ℂ)^t) • term q.1) := by
  let term (q : U → Fin 4) := (∏ i : U, orientationPauliSign (q i)) •
    orientationProduct (fun i => if h : i ∈ U then
      orientationPauli (q ⟨i, h⟩) * A i * (orientationPauli (q ⟨i, h⟩))ᴴ else A i)
  change _ = (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ q : (U → Fin 4) × (Fin (t - U.card) → Fin 4),
    ((2 : ℂ)^U.card / (2 : ℂ)^t) • term q.1)
  rw [minorityOrientation_signed_tensor, Fintype.sum_prod_type]
  change (1 / 2 : ℂ)^U.card • (∑ q, term q) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [smul_smul, mul_comm ((4 : ℂ)^(t - U.card))]
  rw [← Finset.smul_sum, smul_smul, minority_padding_scalar t U.card ht]

/-- Every branch uses the same public-length Pauli tape. Only its first
`U.card` samples are read, even when another branch has a different minority. -/
noncomputable def minorityOrientationTape {I : Type*} {t : ℕ} (U : Finset I) (h : U.card ≤ t) :
    (Fin t → Fin 4) ≃ ((U → Fin 4) × (Fin (t - U.card) → Fin 4)) :=
  let used : U ≃ Fin U.card := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
  let wires : U ⊕ Fin (t - U.card) ≃ Fin t :=
    (used.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))
  (wires.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow U (Fin (t - U.card)) (Fin 4))

theorem minorityOrientation_fixed_tape_tensor {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℕ) (U : Finset I) (ht : U.card ≤ t) (A : I → Matrix Bool Bool ℂ) :
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U ht tape).1
    orientationProduct (fun i => if i ∈ U then (A i)ᵀ else A i) =
      (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ tape : Fin t → Fin 4,
        ((2 : ℂ)^U.card / (2 : ℂ)^t) • (∏ i : U, orientationPauliSign (qOf tape i)) •
          orientationProduct (fun i => if h : i ∈ U then
            orientationPauli (qOf tape ⟨i, h⟩) * A i * (orientationPauli (qOf tape ⟨i, h⟩))ᴴ else A i)) := by
  let branch (q : (U → Fin 4) × (Fin (t - U.card) → Fin 4)) :=
    ((2 : ℂ)^U.card / (2 : ℂ)^t) • (∏ i : U, orientationPauliSign (q.1 i)) •
      orientationProduct (fun i => if h : i ∈ U then
        orientationPauli (q.1 ⟨i, h⟩) * A i * (orientationPauli (q.1 ⟨i, h⟩))ᴴ else A i)
  change _ = (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ tape : Fin t → Fin 4, branch (minorityOrientationTape U ht tape))
  rw [Equiv.sum_comp (minorityOrientationTape U ht) branch]
  exact minorityOrientation_padded_tensor t U ht A

/-- The minority correction acts on the supplied computation registers as
one ciphertext-level Pauli from the common tape. Pristine sites receive the
identity Pauli even when their basis request depends on previous reports. -/
theorem minorityOrientation_tape_conjugation {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℕ) (U : Finset I) (ht : U.card ≤ t) (A : I → Matrix Bool Bool ℂ) :
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U ht tape).1
    let Q (tape : Fin t → Fin 4) := orientationPauliProduct fun i => if h : i ∈ U then qOf tape ⟨i, h⟩ else 0
    orientationProduct (fun i => if i ∈ U then (A i)ᵀ else A i) =
      (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ tape : Fin t → Fin 4,
        ((2 : ℂ)^U.card / (2 : ℂ)^t) • (∏ i : U, orientationPauliSign (qOf tape i)) •
          (Q tape * orientationProduct A * (Q tape)ᴴ)) := by
  dsimp only
  rw [minorityOrientation_fixed_tape_tensor t U ht A]
  have hTape (tape : Fin t → Fin 4) :
      (fun i => orientationPauli (if h : i ∈ U then (minorityOrientationTape U ht tape).1 ⟨i, h⟩ else 0) *
        A i * (orientationPauli (if h : i ∈ U then (minorityOrientationTape U ht tape).1 ⟨i, h⟩ else 0))ᴴ) =
      (fun i => if h : i ∈ U then orientationPauli ((minorityOrientationTape U ht tape).1 ⟨i, h⟩) * A i *
        (orientationPauli ((minorityOrientationTape U ht tape).1 ⟨i, h⟩))ᴴ else A i) := by
    funext i
    by_cases hi : i ∈ U
    · simp only [dif_pos hi]
    · simp only [dif_neg hi, show orientationPauli 0 = 1 from rfl, Matrix.conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one]
  simp only [orientationPauliProduct_conjugation, hTape]

theorem orientationPauliProduct_unitary {I : Type*} [Fintype I] [DecidableEq I] (q : I → Fin 4) :
    orientationPauliProduct q * (orientationPauliProduct q)ᴴ = 1 := by
  classical
  ext x y
  simp only [orientationPauliProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  let term (i : I) (b : Bool) := orientationPauli (q i) (x i) b * star (orientationPauli (q i) (y i) b)
  have h (i : I) : (∑ b : Bool, term i b) = (1 : Matrix Bool Bool ℂ) (x i) (y i) := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun X : Matrix Bool Bool ℂ => X (x i) (y i)) (orientationPauli_unitary (q i))
  change (∑ z : I → Bool, ∏ i, term i (z i)) = _
  rw [← Fintype.prod_sum]
  simp only [h]
  by_cases hxy : x = y
  · subst y
    simp
  · rw [Matrix.one_apply_ne hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- The minority Pauli leaves the maximally mixed computation reference
and the arbitrary auxiliary density unchanged. -/
theorem orientationPauliProduct_reference {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (q : I → Fin 4) (aux : Matrix E E ℂ) :
    let R := I → Bool
    let Ω := ((1 / (Fintype.card R : ℂ)) • (1 : Matrix R R ℂ)) ⊗ₖ aux
    let Q := orientationPauliProduct q ⊗ₖ (1 : Matrix E E ℂ)
    Q * Ω * Qᴴ = Ω := by
  dsimp only
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, orientationPauliProduct_unitary]

/-- Minority transpose padding rescales the physical Kraus branches by
at most one. For every fixed Pauli sample the original joint reference
budget therefore survives unchanged. -/
theorem minorityOrientation_reference_budget {I E B S : Type*}
    [Fintype I] [Fintype E] [Fintype B] [Fintype S] [DecidableEq I] [DecidableEq E] [DecidableEq B]
    (aux : Matrix E E ℂ) (K : S → Matrix B ((I → Bool) × E) ℂ)
    (t : ℕ) (count : S → ℕ) (hCount : ∀ s, count s ≤ t) (q : S → I → Fin 4)
    (haux : aux.PosSemidef)
    (hBudget : ∑ s, refMass (((1 / (Fintype.card (I → Bool) : ℂ)) •
      (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ aux) (K s) ≤ 1) :
    let Ω := ((1 / (Fintype.card (I → Bool) : ℂ)) • (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ aux
    let Q s := orientationPauliProduct (q s) ⊗ₖ (1 : Matrix E E ℂ)
    (∑ s, refMass Ω (Real.sqrt (2 ^ count s / (2 : ℝ)^t) • (K s * Q s))) ≤ 1 := by
  dsimp only
  let Ω := ((1 / (Fintype.card (I → Bool) : ℂ)) • (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ aux
  let Q s := orientationPauliProduct (q s) ⊗ₖ (1 : Matrix E E ℂ)
  have hΩ : Ω.PosSemidef := by
    apply Matrix.PosSemidef.kronecker _ haux
    have h : (0 : ℝ) ≤ 1 / (Fintype.card (I → Bool) : ℝ) := by positivity
    rw [← show ((1 / (Fintype.card (I → Bool) : ℝ) : ℝ) : ℂ) = 1 / (Fintype.card (I → Bool) : ℂ) by push_cast; rfl]
    exact Matrix.PosSemidef.one.smul (α := ℂ) (by exact_mod_cast h)
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) hBudget
  change refMass Ω (Real.sqrt (2 ^ count s / (2 : ℝ)^t) • (K s * Q s)) ≤ refMass Ω (K s)
  have hRatio : 0 ≤ (2 : ℝ)^count s / 2^t := by positivity
  have hRatio' : (2 : ℝ)^count s / 2^t ≤ 1 :=
    div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) (hCount s)) (by positivity)
  have hRef : refMass Ω (K s * Q s) = refMass Ω (K s) := by
    unfold refMass
    have hQ : Q s * Ω * (Q s)ᴴ = Ω := orientationPauliProduct_reference (q s) aux
    have hEq : K s * Q s * Ω * (K s * Q s)ᴴ = K s * (Q s * Ω * (Q s)ᴴ) * (K s)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq, hQ]
  have hMass : 0 ≤ refMass Ω (K s) := by
    simpa only [refMass, Matrix.one_mul] using
      physicalCrossTerm_self_nonneg 1 Ω Matrix.PosSemidef.one hΩ (K s)
  change refMass Ω ((↑(Real.sqrt (2 ^ count s / (2 : ℝ)^t)) : ℂ) • (K s * Q s)) ≤ refMass Ω (K s)
  rw [refMass_real_smul, Real.sq_sqrt hRatio, hRef]
  exact mul_le_of_le_one_left hMass hRatio'

/-- The same fixed-tape normalization persists under the preparation Fourier
transform, even though each Kraus record uses its own minority sites. -/
theorem minorityOrientation_fourier_budget {I E B S G : Type*}
    [Fintype I] [Fintype E] [Fintype B] [Fintype S] [Fintype G] [AddCommGroup G]
    [DecidableEq I] [DecidableEq E] [DecidableEq B]
    (aux : Matrix E E ℂ) (K : G → S → Matrix B ((I → Bool) × E) ℂ)
    (t : ℕ) (count : S → ℕ) (hCount : ∀ s, count s ≤ t) (q : S → I → Fin 4)
    (haux : aux.PosSemidef) :
    let Ω := ((1 / (Fintype.card (I → Bool) : ℂ)) • (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ aux
    let Q s := orientationPauliProduct (q s) ⊗ₖ (1 : Matrix E E ℂ)
    let L s (u : G) := Real.sqrt (2 ^ count s / (2 : ℝ)^t) • (K u s * Q s)
    (∀ u, ∑ s, refMass Ω (K u s) ≤ 1) →
      (∑ s, ∑ χ : AddChar G ℂ, refMass Ω (instrumentFourierCoeff (L s) χ)) ≤ 1 := by
  dsimp only
  intro hBudget
  simp_rw [instrumentFourier_parseval]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hCard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _ : G, (1 : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
      exact minorityOrientation_reference_budget aux (K u) t count hCount q haux (hBudget u)
    _ = 1 := by simp [hCard]

/-- Global conjugation preserves the recorded probability of every complete
branch, including the entire quantum prover strategy and residual state. -/
theorem refMass_conjugated_branch {A B : Type*} [Fintype A] [Fintype B]
    (Ω : Matrix A A ℂ) (K : Matrix B A ℂ) :
    refMass (Ω.map star) K = refMass Ω (K.map star) := by
  let f := starRingEnd ℂ
  have hQ : (Kᴴ).map f = (K.map f)ᴴ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
    rfl
  have hM : (Ω.map f).map f = Ω := by
    ext i j
    simp only [Matrix.map_apply]
    exact star_star _
  have h : (K * Ω.map f * Kᴴ).map f = K.map f * Ω * (K.map f)ᴴ := by
    rw [Matrix.map_mul (f := f), Matrix.map_mul (f := f), hM, hQ]
  have hTrace (X : Matrix B B ℂ) : ((X.map f).trace).re = X.trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.conj_re (X i i)
  exact (hTrace _).symm.trans (congrArg (fun X : Matrix B B ℂ => X.trace.re) h)

end QSampVerif
