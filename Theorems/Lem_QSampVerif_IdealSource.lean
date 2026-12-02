import Definitions.Def_QAlgorithms_Defs_Channel

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate

/-- Trace out the extracted data register, retaining the flag and memory. -/
def traceExtracted {Q R : Type*} [Fintype Q]
    (X : Matrix (Q × R) (Q × R) ℂ) : Matrix R R ℂ :=
  Matrix.of fun u v => ∑ q : Q, X (q, u) (q, v)

/-- The partial trace preserves the total trace on arbitrary matrices. -/
theorem traceExtracted_trace {Q R : Type*} [Fintype Q] [Fintype R]
    (X : Matrix (Q × R) (Q × R) ℂ) : (traceExtracted X).trace = X.trace := by
  change (∑ r : R, ∑ q : Q, X (q, r) (q, r)) = ∑ p : Q × R, X p p
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun p : Q × R => X p p)).symm

/-- Computational-basis projector onto one conjugation flag sector. -/
def flagProjector (M : Type*) [DecidableEq M] (b : Bool) : Matrix (Bool × M) (Bool × M) ℂ :=
  Matrix.diagonal fun p => if p.1 = b then 1 else 0

private theorem flagProjector_mul {M : Type*} [Fintype M] [DecidableEq M] (b c : Bool) :
    flagProjector M b * flagProjector M c = if b = c then flagProjector M b else 0 := by
  ext ⟨u, i⟩ ⟨v, j⟩
  rcases b with _ | _ <;> rcases c with _ | _ <;> cases u <;> cases v <;>
    simp [flagProjector, Matrix.diagonal_apply, Prod.ext_iff]

/-- One of the remaining-memory maps in Section 12, applied to the output of the fixed
reference channel. Its definition depends only on that output and the flag bit. -/
noncomputable def sourceMemorySector {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (b : Bool) : Matrix (Bool × M) (Bool × M) ℂ :=
  flagProjector M b * traceExtracted X * flagProjector M b

private theorem flagProjector_mul_sector {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (b c : Bool) :
    flagProjector M b * sourceMemorySector X c = if b = c then sourceMemorySector X c else 0 := by
  unfold sourceMemorySector
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, flagProjector_mul]
  split_ifs with h <;> simp [h]

private theorem sector_mul_flagProjector {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (b c : Bool) :
    sourceMemorySector X b * flagProjector M c = if b = c then sourceMemorySector X b else 0 := by
  unfold sourceMemorySector
  rw [Matrix.mul_assoc (flagProjector M b * traceExtracted X), flagProjector_mul]
  split_ifs <;> simp

theorem sourceMemorySector_supported {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (b : Bool) :
    flagProjector M b * sourceMemorySector X b * flagProjector M b = sourceMemorySector X b := by
  rw [flagProjector_mul_sector, if_pos rfl, sector_mul_flagProjector, if_pos rfl]

/-- Recording a flag sector and tracing out the extracted part preserves total trace when
the two sectors are summed. -/
theorem sourceMemorySector_sum_trace {Q M : Type*} [Fintype Q] [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) :
    (sourceMemorySector X false + sourceMemorySector X true).trace = X.trace := by
  rw [← traceExtracted_trace X]
  rw [Matrix.trace_add]
  unfold Matrix.trace
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨b, m⟩ _
  cases b <;> simp [Matrix.diag_apply, sourceMemorySector, flagProjector, Matrix.diagonal_mul,
    Matrix.mul_diagonal]

/-- Extract one computational-basis component of the first register. -/
def selectData {Q R : Type*} [DecidableEq Q] [DecidableEq R]
    (q : Q) : Matrix R (Q × R) ℂ :=
  Matrix.of fun u p => if p = (q, u) then 1 else 0

private theorem selectData_mul_conjTranspose {Q R : Type*}
    [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
    (q : Q) (X : Matrix (Q × R) (Q × R) ℂ) (u v : R) :
    ((selectData (R := R) q * X * (selectData (R := R) q)ᴴ : Matrix R R ℂ) u v) =
      X (q, u) (q, v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (q, v)]
  · simp only [Matrix.conjTranspose_apply, selectData, Matrix.of_apply, if_true, star_one, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (q, u)]
    · simp
    · intro p _ hp
      simp [hp]
    · simp
  · intro p _ hp
    simp [Matrix.conjTranspose_apply, selectData, hp]
  · simp

/-- The partial trace has one Kraus operator for each discarded basis component. -/
theorem traceExtracted_kraus {Q R : Type*}
    [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
    (X : Matrix (Q × R) (Q × R) ℂ) :
    traceExtracted X = ∑ q : Q, selectData (R := R) q * X * (selectData (R := R) q)ᴴ := by
  ext u v
  simp only [traceExtracted, Matrix.of_apply, Matrix.sum_apply, selectData_mul_conjTranspose]

private theorem flagProjector_conjTranspose {M : Type*} [DecidableEq M] (b : Bool) :
    (flagProjector M b)ᴴ = flagProjector M b := by
  ext ⟨x, m⟩ ⟨y, n⟩
  by_cases h : (x, m) = (y, n)
  · cases h
    by_cases hb : x = b <;> simp [flagProjector, Matrix.conjTranspose_apply, hb]
  · have h' := Ne.symm h
    simp [flagProjector, Matrix.conjTranspose_apply, h, h']

/-- The remaining-memory map of a fixed reference channel has an explicit finite Kraus
representation, independently of the requested preparation and answer label. -/
theorem sourceMemorySector_kraus_of_channel {Q M E : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Φ : Superop E (Q × (Bool × M))) (hΦ : IsChannel Φ) (b : Bool) :
    ∃ (m : ℕ) (K : (Q × Fin m) → Matrix (Bool × M) E ℂ),
      ∀ ξ, sourceMemorySector (Φ ξ) b = krausApply K ξ := by
  obtain ⟨m, K, _, hK⟩ := hΦ
  refine ⟨m, fun p => flagProjector M b * selectData (R := Bool × M) p.1 * K p.2, ?_⟩
  intro ξ
  rw [hK, sourceMemorySector, traceExtracted_kraus]
  simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.conjTranspose_mul, flagProjector_conjTranspose, Matrix.mul_assoc]

/-- The two memory sectors of a reference channel jointly preserve the input trace. -/
theorem sourceMemorySector_channel_trace {Q M E : Type*}
    [Fintype Q] [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Φ : Superop E (Q × (Bool × M))) (hΦ : IsChannel Φ) (ξ : Matrix E E ℂ) :
    (sourceMemorySector (Φ ξ) false + sourceMemorySector (Φ ξ) true).trace = ξ.trace := by
  rw [sourceMemorySector_sum_trace]
  obtain ⟨m, K, hNorm, hK⟩ := hΦ
  rw [hK, krausApply, Matrix.trace_sum]
  calc
    _ = ∑ k : Fin m, ((K k)ᴴ * K k * ξ).trace := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.trace_mul_comm (K k * ξ), Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, hNorm, Matrix.one_mul]

/-- Measurement of one label in the ideal source channel of Section 12. The two supplied
state projectors describe the requested state and its conjugate. Tracing the fixed reference
output and dephasing the flag produce the two memory sectors; each ideal label has the same
factor `1 / card Q`. -/
theorem idealSource_label_branch {Q M : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M] (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ)
    (A B : Matrix Q Q ℂ) (hA : A * A = A) (hB : B * B = B) :
    let P := A ⊗ₖ flagProjector M false + B ⊗ₖ flagProjector M true
    P * ((1 / (Fintype.card Q : ℂ)) •
      ((1 : Matrix Q Q ℂ) ⊗ₖ (sourceMemorySector X false + sourceMemorySector X true))) * P =
      (1 / (Fintype.card Q : ℂ)) •
        (A ⊗ₖ sourceMemorySector X false + B ⊗ₖ sourceMemorySector X true) := by
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    flagProjector_mul_sector, sector_mul_flagProjector, hA, hB]

/-- Depolarize the extracted data, then dephase the orientation flag. -/
noncomputable def dephaseDepolarizedSource {Q M : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M]
    (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) :
    Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ :=
  let mixed := (1 / (Fintype.card Q : ℂ)) • ((1 : Matrix Q Q ℂ) ⊗ₖ traceExtracted X)
  let P₀ := (1 : Matrix Q Q ℂ) ⊗ₖ flagProjector M false
  let P₁ := (1 : Matrix Q Q ℂ) ⊗ₖ flagProjector M true
  P₀ * mixed * P₀ + P₁ * mixed * P₁

private theorem dephaseDepolarizedSource_eq {Q M : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M] (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) :
    dephaseDepolarizedSource X = (1 / (Fintype.card Q : ℂ)) •
      ((1 : Matrix Q Q ℂ) ⊗ₖ (sourceMemorySector X false + sourceMemorySector X true)) := by
  simp only [dephaseDepolarizedSource, sourceMemorySector, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← smul_add, Matrix.kronecker_add]

/-- The labelled ideal preparation applied after a fixed reference channel. -/
noncomputable def idealSource {Q M E : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M]
    (Φ : Superop E (Q × (Bool × M))) (A B : Q → Matrix Q Q ℂ) :
    Superop E (Q × (Q × (Bool × M))) :=
  fun ξ => ∑ v : Q,
    let P := A v ⊗ₖ flagProjector M false + B v ⊗ₖ flagProjector M true
    Matrix.single v v (1 : ℂ) ⊗ₖ (P * dephaseDepolarizedSource (Φ ξ) * P)

/-- Section 12's exact ideal source formula, with the state and its conjugate supplied as
families of projectors. Each memory map depends solely on the fixed reference channel. -/
theorem idealSource_eq {Q M E : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M] (Φ : Superop E (Q × (Bool × M))) (A B : Q → Matrix Q Q ℂ)
    (hA : ∀ v, A v * A v = A v) (hB : ∀ v, B v * B v = B v) (ξ : Matrix E E ℂ) :
    idealSource Φ A B ξ = (1 / (Fintype.card Q : ℂ)) • ∑ v : Q,
      Matrix.single v v (1 : ℂ) ⊗ₖ
        (A v ⊗ₖ sourceMemorySector (Φ ξ) false + B v ⊗ₖ sourceMemorySector (Φ ξ) true) := by
  simp only [idealSource, dephaseDepolarizedSource_eq, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [idealSource_label_branch (Φ ξ) (A v) (B v) (hA v) (hB v), Matrix.kronecker_smul]

/-- Each label has the same weight, even when the weights are conditioned on the orientation
flag. The trace on either sector is unchanged apart from the uniform label factor. -/
theorem idealSource_sector_label_trace {Q M : Type*} [Fintype Q]
    [Fintype M] [DecidableEq M] (X : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ)
    (A : Matrix Q Q ℂ) (hA : A.trace = 1) (b : Bool) :
    ((1 / (Fintype.card Q : ℂ)) • (A ⊗ₖ sourceMemorySector X b)).trace =
      (1 / (Fintype.card Q : ℂ)) * (sourceMemorySector X b).trace := by
  rw [Matrix.trace_smul, Matrix.trace_kronecker, hA, one_mul, smul_eq_mul]

end QSampVerif
