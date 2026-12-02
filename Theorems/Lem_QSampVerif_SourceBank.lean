import Theorems.Lem_QSampVerif_TagEdge
import Theorems.Lem_QSampVerif_IdealSource
import Theorems.Lem_QSampVerif_FactorizableInputMass

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate ComplexOrder

/-- The nine-qubit source basis of Section 12, parameterized by the number of extracted
qubits so that each tag or computation register uses the same one-site projector. -/
noncomputable def sourceBankState {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun x y => ∏ i, sourceTagState (W i, v i) (x i) (y i)

theorem sourceBankState_mul {n : ℕ} (W : Fin n → Fin 5) (v w : Qubits n) :
    sourceBankState W v * sourceBankState W w = if v = w then sourceBankState W v else 0 := by
  classical
  have hEntry (x y : Qubits n) :
      (sourceBankState W v * sourceBankState W w) x y =
        ∏ i, (sourceTagState (W i, v i) * sourceTagState (W i, w i)) (x i) (y i) := by
    simp only [Matrix.mul_apply, sourceBankState, Matrix.of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]
  ext x y
  rw [hEntry]
  simp only [sourceTagState_mul]
  by_cases h : v = w
  · subst w
    simp [sourceBankState]
  · simp only [if_neg h, Matrix.zero_apply]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem sourceBankState_sum {n : ℕ} (W : Fin n → Fin 5) :
    (∑ v : Qubits n, sourceBankState W v) = 1 := by
  classical
  ext x y
  simp only [Matrix.sum_apply, sourceBankState, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i (a : Bool) => sourceTagState (W i, a) (x i) (y i))]
  have hOne (i : Fin n) : (∑ a : Bool, sourceTagState (W i, a) (x i) (y i)) =
      (1 : Matrix Bool Bool ℂ) (x i) (y i) := by
    simpa only [Matrix.sum_apply] using congrFun (congrFun (sourceTagState_sum (W i)) (x i)) (y i)
  simp_rw [hOne]
  by_cases h : x = y
  · subst y
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem sourceBankState_hermitian {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    (sourceBankState W v)ᴴ = sourceBankState W v := by
  ext x y
  simp only [Matrix.conjTranspose_apply, sourceBankState, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (congrFun (sourceTagState_hermitian (W i) (v i)) (x i)) (y i)

theorem sourceBankState_trace {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    (sourceBankState W v).trace = 1 := by
  classical
  change (∑ x : Qubits n, ∏ i, sourceTagState (W i, v i) (x i) (x i)) = _
  rw [← Fintype.prod_sum (fun i (b : Bool) => sourceTagState (W i, v i) b b)]
  have hOne (i : Fin n) : (∑ b : Bool, sourceTagState (W i, v i) b b) = 1 :=
    sourceTagState_trace (W i) (v i)
  simp only [hOne, Finset.prod_const_one]

theorem sourceBankState_conj {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    (sourceBankState W v).map star =
      sourceBankState (fun i => (sourceTagConjugation (W i, v i)).1)
        (fun i => (sourceTagConjugation (W i, v i)).2) := by
  ext x y
  simp only [Matrix.map_apply, sourceBankState, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (congrFun (sourceTagState_conj (W i, v i)) (x i)) (y i)

/-- The flag-controlled projection explicitly includes complex conjugation of the bank and
leaves the residual prover memory untouched. -/
noncomputable def sourceExtractionProjector {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n)
    (M : Type*) [DecidableEq M] : Matrix (Qubits n × (Bool × M)) (Qubits n × (Bool × M)) ℂ :=
  sourceBankState W v ⊗ₖ flagProjector M false +
    (sourceBankState W v).map star ⊗ₖ flagProjector M true

/-- The test's flag-dependent measurement has a positive preparation projector. -/
theorem sourceBankState_posSemidef {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    (sourceBankState W v).PosSemidef := by
  classical
  have h := Matrix.posSemidef_conjTranspose_mul_self (sourceBankState W v)
  simpa only [sourceBankState_hermitian, sourceBankState_mul, if_true] using h

theorem sourceExtractionProjector_hermitian {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n)
    (M : Type*) [DecidableEq M] : (sourceExtractionProjector W v M)ᴴ = sourceExtractionProjector W v M := by
  simp only [sourceExtractionProjector, sourceBankState_conj, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, sourceBankState_hermitian, flagProjector_conjTranspose]

theorem sourceExtractionProjector_idempotent {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n)
    (M : Type*) [Fintype M] [DecidableEq M] :
    sourceExtractionProjector W v M * sourceExtractionProjector W v M = sourceExtractionProjector W v M := by
  simp only [sourceExtractionProjector, sourceBankState_conj, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, sourceBankState_mul, if_true, flagProjector_mul, Bool.false_eq_true,
    Bool.true_eq_false, if_false, Matrix.kronecker_zero, zero_add, add_zero]

/-- The virtual check's failure probability on an extracted pure branch is exactly
its squared projected amplitude. Squaring introduces no additional loss. -/
theorem sourceExtraction_failure_eq_projectedBornWeight {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n)
    (M : Type*) [Fintype M] [DecidableEq M] (ψ : Qubits n × (Bool × M) → ℂ) :
    let P := sourceExtractionProjector W v M
    (((1 - P) * Matrix.vecMulVec ψ (star ψ)).trace).re = ∑ x, ‖((1 - P) *ᵥ ψ) x‖ ^ 2 := by
  let P := sourceExtractionProjector W v M
  have hPP : (1 - P)ᴴ * (1 - P) = 1 - P := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, P, sourceExtractionProjector_hermitian,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, sourceExtractionProjector_idempotent]
    abel
  change (((1 - P) * Matrix.vecMulVec ψ (star ψ)).trace).re = _
  rw [← refMass_ket, refMass, Matrix.trace_mul_cycle, hPP]

end QSampVerif
