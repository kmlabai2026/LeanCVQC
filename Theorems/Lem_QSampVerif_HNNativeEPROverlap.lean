import Theorems.Lem_QSampVerif_HonestSourceEPRInput
import Theorems.Lem_QSampVerif_RoundEffects
import Theorems.Lem_QSampVerif_NativeComplexConjugation
import Theorems.Lem_QSampVerif_COCircuitInputLoading

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Matrix

noncomputable section

/-- Retain precisely the output rows of a report event. The input labels
are the shared EPR coordinates before either party's measurement. -/
def reportRows {I O : Type*} (U : Matrix O I ℂ) (accept : O → Bool) : Matrix O I ℂ :=
  Matrix.of fun x i => if accept x then U x i else 0

/-- On EPR, conjugating the first operation converts its action to the
adjoint in the coefficient matrix indexed by Bob then Alice. -/
def eprOutput {I A B : Type*} [Fintype I]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) : Matrix B A ℂ :=
  c • (V * Uᴴ)

theorem eprOutput_apply {I A B : Type*} [Fintype I]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) (b : B) (a : A) :
    eprOutput c U V b a = c * ∑ i, V b i * star (U a i) := by
  simp only [eprOutput, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]

theorem reportRows_eprOutput {I A B : Type*} [Fintype I]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) (p : A → Bool) (q : B → Bool)
    (b : B) (a : A) :
    eprOutput c (reportRows U p) (reportRows V q) b a =
      if p a && q b then eprOutput c U V b a else 0 := by
  cases hp : p a <;> cases hq : q b <;> simp [eprOutput_apply, reportRows, hp, hq]

private theorem sum_norm_matrix {A B : Type*} [Fintype A] [Fintype B] (M : Matrix B A ℂ) :
    ((∑ b, ∑ a, ‖M b a‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
  simp only [Complex.ofReal_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The joint Born weight of two filtered reports is the overlap of the two
effects on the EPR input space, with the original EPR normalization. -/
theorem eprOutput_born {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) :
    (∑ b, ∑ a, ‖eprOutput c U V b a‖ ^ 2) =
      ‖c‖ ^ 2 * (((Vᴴ * V) * (Uᴴ * U)).trace).re := by
  have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hTrace : (eprOutput c U V)ᴴ * eprOutput c U V =
      (star c * c) • (U * (Vᴴ * V) * Uᴴ) := by
    simp only [eprOutput, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [mul_comm c (star c)]
  have hCycle : (U * (Vᴴ * V) * Uᴴ).trace = ((Vᴴ * V) * (Uᴴ * U)).trace := by
    calc
      _ = (Uᴴ * U * (Vᴴ * V)).trace := Matrix.trace_mul_cycle _ _ _
      _ = _ := Matrix.trace_mul_comm _ _
  have hm := congrArg Complex.re (sum_norm_matrix (eprOutput c U V))
  rw [Complex.ofReal_re, hTrace, hc, Matrix.trace_smul, hCycle, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hm
  exact hm

/-- Specialization with literal Boolean acceptance predicates on the two
output registers. Either may ignore trailing unused report wires. -/
theorem eprReport_born {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) (p : A → Bool) (q : B → Bool) :
    (∑ b, ∑ a, if p a && q b then ‖eprOutput c U V b a‖ ^ 2 else 0) =
      ‖c‖ ^ 2 *
        (((reportRows V q)ᴴ * reportRows V q * ((reportRows U p)ᴴ * reportRows U p)).trace).re := by
  rw [← eprOutput_born c (reportRows U p) (reportRows V q)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [reportRows_eprOutput]
  cases h : p a && q b <;> simp

private def auxiliaryLinear {k n : ℕ} (h : k ≤ n) : QState k →ₗ[ℂ] QState n where
  toFun := auxiliarySeed h
  map_add' f g := by
    funext x
    unfold auxiliarySeed
    by_cases hx : ∀ j : Fin n, k ≤ j.val → x j = false
    · simp only [if_pos hx, Pi.add_apply]
    · simp only [Pi.add_apply, if_neg hx, add_zero]
  map_smul' c f := by
    funext x
    unfold auxiliarySeed
    by_cases hx : ∀ j : Fin n, k ≤ j.val → x j = false
    · simp only [if_pos hx, Pi.smul_apply, RingHom.id_apply]
    · simp only [Pi.smul_apply, if_neg hx, smul_zero]

/-- Columns give the circuit output for each basis label of the live data,
with every additional input initialized to zero. -/
def nativeSeedMatrix {k n : ℕ} (h : k ≤ n) (C : Layered n) :
    Matrix (Qubits n) (Qubits k) ℂ :=
  LinearMap.toMatrix' ((nativeCircuitLinear C).comp (auxiliaryLinear h))

theorem nativeSeedMatrix_mulVec {k n : ℕ} (h : k ≤ n) (C : Layered n) (ψ : QState k) :
    nativeSeedMatrix h C *ᵥ ψ = runLayered C (auxiliarySeed h ψ) := by
  change Matrix.toLin' (LinearMap.toMatrix' _) ψ = _
  rw [Matrix.toLin'_toMatrix']
  exact nativeCircuitLinear_apply C _

theorem nativeSeedMatrix_apply {k n : ℕ} (h : k ≤ n) (C : Layered n) (x : Qubits n) (i : Qubits k) :
    nativeSeedMatrix h C x i = runLayered C (auxiliarySeed h (Pi.single i 1)) x := by
  rw [nativeSeedMatrix, LinearMap.toMatrix'_apply]
  exact congrFun (nativeCircuitLinear_apply C _) x

private theorem sourceEPR_slice (k : ℕ) (i : Qubits k) :
    (fun j => sourceEPR k (j, i)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k • Pi.single i (1 : ℂ) := by
  funext j
  by_cases h : j = i <;> simp [sourceEPR, h, Pi.single]

/-- Exact amplitudes after the conjugated first circuit on an EPR pair. -/
theorem nativeEPR_first {k n : ℕ} (ha : k ≤ n) (A : Layered n)
    (a : Qubits n) (i : Qubits k) :
    runLayered (conjugateNativeCircuit A) (auxiliarySeed ha (fun j => sourceEPR k (j, i))) a =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) * star (nativeSeedMatrix ha A a i) := by
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k
  have hReal : star c = c := by
    simp only [c, star_pow, Complex.star_def, Complex.conj_ofReal]
  have hInput (i : Qubits k) :
      (fun j => star (sourceEPR k (j, i))) = c • Pi.single i (1 : ℂ) := by
    rw [show (fun j => star (sourceEPR k (j, i))) = star (fun j => sourceEPR k (j, i)) from rfl,
      sourceEPR_slice, star_smul, hReal]
    congr 1
    funext j
    by_cases h : j = i <;> simp [Pi.single, h]
  have hConj := congrFun (conjugateNativeCircuit_run A
    (fun y => star (auxiliarySeed ha (fun j => sourceEPR k (j, i)) y))) a
  simp only [star_star] at hConj
  rw [hConj]
  have hStarSeed :
      (fun x => star (auxiliarySeed ha (fun j => sourceEPR k (j, i)) x)) =
        auxiliarySeed ha (fun j => star (sourceEPR k (j, i))) := by
    funext x
    unfold auxiliarySeed
    split <;> simp only [star_zero]
  rw [hStarSeed, hInput]
  have hMap := congrFun (((nativeCircuitLinear A).comp (auxiliaryLinear ha)).map_smul c (Pi.single i 1)) a
  change (nativeCircuitLinear A (auxiliarySeed ha (c • Pi.single i 1))) a =
    c * (nativeCircuitLinear A (auxiliarySeed ha (Pi.single i 1))) a at hMap
  simp only [nativeCircuitLinear_apply] at hMap
  rw [hMap, star_mul, hReal, nativeSeedMatrix_apply]
  exact mul_comm _ _

/-- Feed a literal shared EPR input through two native measurement programs.
The conjugate first program and the original second program realize the
same rectangular overlap as the abstract effect formula. -/
theorem nativeEPR_run {k n m : ℕ} (ha : k ≤ n) (hb : k ≤ m) (A : Layered n) (B : Layered m)
    (a : Qubits n) (b : Qubits m) :
    runLayered B (auxiliarySeed hb (fun i =>
      runLayered (conjugateNativeCircuit A) (auxiliarySeed ha (fun j => sourceEPR k (j, i))) a)) b =
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) (nativeSeedMatrix ha A) (nativeSeedMatrix hb B) b a := by
  simp_rw [nativeEPR_first ha A]
  rw [← nativeSeedMatrix_mulVec, eprOutput_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end

end QSampVerif.HNTest.NativeMeasurement
