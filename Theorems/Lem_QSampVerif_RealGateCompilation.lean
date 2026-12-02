import Mathlib.Analysis.CStarAlgebra.Matrix
import Theorems.Lem_QSampVerif_CircuitApproximation
import Theorems.Lem_QSampVerif_LocalGateEmbedding
import Theorems.Lem_QSampVerif_RealCompilerRounding
import Theorems.Lem_QSampVerif_Realification
import Theorems.Thm_QSampVerif_runLayered_preserves_born_weight

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

namespace RealInstr

/-- Toffoli conjugates CCZ by a Hadamard on its target wire. -/
theorem h_ccz_h_apply {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : Qubits n → ℝ) :
    (RealInstr.h k).apply ((RealInstr.ccz i j k).apply ((RealInstr.h k).apply ψ)) =
      fun x => ψ (Function.update x k (xor (x k) (x i && x j))) := by
  funext x
  have hSq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  cases hi : x i <;> cases hj : x j <;> cases hk : x k <;>
    simp [RealInstr.apply, Function.update_of_ne hik, Function.update_of_ne hjk,
      Function.update_idem, hi, hj, hk]
  all_goals
    ring_nf
    rw [hSq]
    ring

/-- One-wire Hadamard in the real computational basis. -/
private noncomputable def hadamardBlock : Matrix Bool Bool ℝ :=
  fun a b => if a && b then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹

private theorem det_hadamardBlock : hadamardBlock.det = -1 := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv hadamardBlock, Matrix.det_fin_two]
  change (Real.sqrt 2)⁻¹ * (-(Real.sqrt 2)⁻¹) -
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = -1
  have hSq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  nlinarith only [hSq]

/-- Wire-local Hadamard, specified as one block for each spectator configuration. -/
noncomputable def hadamardMatrix {n : ℕ} (i : Fin n) : Matrix (Qubits n) (Qubits n) ℝ :=
  (Matrix.blockDiagonal (fun _ : {j : Fin n // j ≠ i} → Bool => hadamardBlock)).submatrix
    (Equiv.funSplitAt i Bool) (Equiv.funSplitAt i Bool)

private theorem funSplitAt_update_symm {n : ℕ} (i : Fin n) (x : Qubits n) (b : Bool) :
    (Equiv.funSplitAt i Bool).symm (b, (Equiv.funSplitAt i Bool x).2) =
      Function.update x i b := by
  apply (Equiv.funSplitAt i Bool).injective
  apply Prod.ext
  · simp
  · funext j
    simp [Function.update_of_ne j.property]

theorem mulVec_hadamardMatrix {n : ℕ} (i : Fin n) (ψ : Qubits n → ℝ) :
    (hadamardMatrix i).mulVec ψ = (RealInstr.h i).apply ψ := by
  funext x
  let e := Equiv.funSplitAt i Bool
  change (∑ y, Matrix.blockDiagonal (fun _ : {j : Fin n // j ≠ i} → Bool => hadamardBlock)
    (e x) (e y) * ψ y) = _
  rw [Fintype.sum_equiv e _ (fun p => Matrix.blockDiagonal
    (fun _ : {j : Fin n // j ≠ i} → Bool => hadamardBlock) (e x) p * ψ (e.symm p))
    (by intro y; simp)]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq]
  have hUpdate (b : Bool) : (Equiv.funSplitAt i Bool).symm (b, fun j => x j.1) =
      Function.update x i b := funSplitAt_update_symm i x b
  simp only [Finset.mem_univ, if_true, e, Equiv.funSplitAt_apply, hUpdate,
    Fintype.sum_bool, hadamardBlock]
  cases h : x i <;> simp [RealInstr.apply, h] <;> ring

/-- Three-wire local Hadamard is orientation-preserving on real amplitudes. -/
theorem det_hadamardMatrix_three (i : Fin 3) : (hadamardMatrix i).det = 1 := by
  rw [hadamardMatrix, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp only [det_hadamardBlock, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  norm_num

/-- CCZ is diagonal in the real computational basis. -/
noncomputable def cczMatrix {n : ℕ} (i j k : Fin n) : Matrix (Qubits n) (Qubits n) ℝ :=
  Matrix.diagonal fun x => if x i && x j && x k then -1 else 1

theorem mulVec_cczMatrix {n : ℕ} (i j k : Fin n) (ψ : Qubits n → ℝ) :
    (cczMatrix i j k).mulVec ψ = (RealInstr.ccz i j k).apply ψ := by
  funext x
  rw [cczMatrix, Matrix.mulVec_diagonal]
  simp only [RealInstr.apply]
  split <;> ring

/-- CCZ on the three distinct wires is orientation-reversing. -/
theorem det_cczMatrix_three (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (cczMatrix i j k).det = -1 := by
  rw [cczMatrix, Matrix.det_diagonal]
  let allSet : Qubits 3 := fun _ => true
  have hExhaust (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  have hUnique (x : Qubits 3) (hx : (x i && x j && x k) = true) : x = allSet := by
    simp only [Bool.and_eq_true] at hx
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    funext l
    rcases hExhaust l with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  rw [Finset.prod_eq_single allSet]
  · rfl
  · intro x _ hx
    exact if_neg (fun h => hx (hUnique x h))
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The real matrix of Toffoli obtained by CCZ conjugation. -/
noncomputable def toffoliMatrix {n : ℕ} (i j k : Fin n) : Matrix (Qubits n) (Qubits n) ℝ :=
  hadamardMatrix k * cczMatrix i j k * hadamardMatrix k

theorem mulVec_toffoliMatrix {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : Qubits n → ℝ) :
    (toffoliMatrix i j k).mulVec ψ = fun x => ψ (Function.update x k (xor (x k) (x i && x j))) := by
  simp only [toffoliMatrix, ← Matrix.mulVec_mulVec, mulVec_hadamardMatrix, mulVec_cczMatrix]
  exact h_ccz_h_apply i j k hik hjk ψ

/-- Three-wire Toffoli is orientation-reversing on real amplitudes. -/
theorem det_toffoliMatrix_three (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (toffoliMatrix i j k).det = -1 := by
  simp [toffoliMatrix, det_hadamardMatrix_three, det_cczMatrix_three i j k hij hik hjk]

private lemma h_apply_coe {n : ℕ} (i : Fin n) (ψ : Qubits n → ℝ) :
    (fun x => (((RealInstr.h i).apply ψ x : ℝ) : ℂ)) =
      (Instr.h i).apply (fun x => (ψ x : ℂ)) := by
  funext x
  cases hx : x i <;>
    simp [RealInstr.apply, Instr.apply, apply1, hMat, hx, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_inv] <;> ring

/-- Real Hadamard and CCZ both preserve the squared Euclidean norm. -/
theorem sum_sq_apply {n : ℕ} (g : RealInstr n) (ψ : Qubits n → ℝ) :
    ∑ x, (g.apply ψ x) ^ 2 = ∑ x, (ψ x) ^ 2 := by
  cases g with
  | h i =>
    have h := runLayered_preserves_born_weight [[.h i]] (fun x => (ψ x : ℂ))
    change (∑ x, ‖(Instr.h i).apply (fun y => (ψ y : ℂ)) x‖ ^ 2) =
      ∑ x, ‖(ψ x : ℂ)‖ ^ 2 at h
    rw [← h_apply_coe] at h
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  | ccz i j k =>
    apply Finset.sum_congr rfl
    intro x _
    simp only [RealInstr.apply]
    split <;> ring

/-- The real gate as a linear map on its Euclidean amplitude space. -/
noncomputable def toLinearMap {n : ℕ} (g : RealInstr n) :
    EuclideanSpace ℝ (Qubits n) →ₗ[ℝ] EuclideanSpace ℝ (Qubits n) where
  toFun ψ := WithLp.toLp 2 (g.apply ψ.ofLp)
  map_add' ψ φ := by
    apply WithLp.ofLp_injective 2
    funext x
    change g.apply (fun y => ψ.ofLp y + φ.ofLp y) x = g.apply ψ.ofLp x + g.apply φ.ofLp x
    cases g <;> simp only [RealInstr.apply]
    · split <;> ring
    · split <;> ring
  map_smul' a ψ := by
    apply WithLp.ofLp_injective 2
    funext x
    change g.apply (fun y => a * ψ.ofLp y) x = a * g.apply ψ.ofLp x
    cases g <;> simp only [RealInstr.apply]
    · split <;> ring
    · split <;> ring

/-- The continuous linear operator representing a real instruction. -/
noncomputable def toCLM {n : ℕ} (g : RealInstr n) :
    EuclideanSpace ℝ (Qubits n) →L[ℝ] EuclideanSpace ℝ (Qubits n) :=
  g.toLinearMap.toContinuousLinearMap

theorem toCLM_apply {n : ℕ} (g : RealInstr n) (ψ : EuclideanSpace ℝ (Qubits n)) :
    g.toCLM ψ = WithLp.toLp 2 (g.apply ψ.ofLp) :=
  rfl

theorem norm_toCLM_apply {n : ℕ} (g : RealInstr n) (ψ : EuclideanSpace ℝ (Qubits n)) :
    ‖g.toCLM ψ‖ = ‖ψ‖ := by
  have h : ‖g.toCLM ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, toCLM_apply]
    exact sum_sq_apply g ψ.ofLp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Evaluate a synthesized gate word as one continuous linear map, in circuit order. -/
noncomputable def wordCLM {n : ℕ} (word : List (RealInstr n)) :
    EuclideanSpace ℝ (Qubits n) →L[ℝ] EuclideanSpace ℝ (Qubits n) :=
  match word with
  | [] => ContinuousLinearMap.id ℝ _
  | g :: tail => (wordCLM tail).comp g.toCLM

theorem wordCLM_apply {n : ℕ} (word : List (RealInstr n))
    (ψ : EuclideanSpace ℝ (Qubits n)) :
    wordCLM word ψ = WithLp.toLp 2 (word.foldl (fun v g => g.apply v) ψ.ofLp) := by
  induction word generalizing ψ with
  | nil => rfl
  | cons g tail ih =>
    change wordCLM tail (g.toCLM ψ) = _
    rw [ih, toCLM_apply]
    rfl

theorem norm_wordCLM_apply {n : ℕ} (word : List (RealInstr n))
    (ψ : EuclideanSpace ℝ (Qubits n)) : ‖wordCLM word ψ‖ = ‖ψ‖ := by
  induction word generalizing ψ with
  | nil => rfl
  | cons g tail ih =>
    change ‖wordCLM tail (g.toCLM ψ)‖ = _
    rw [ih, norm_toCLM_apply]

end RealInstr

/-- Readout of a real Euclidean amplitude vector in the computational basis. -/
noncomputable def realBornReadout {α : Type*} [Fintype α] (ψ : EuclideanSpace ℝ α)
    (read : α → Option Str) (z : Option Str) : ℝ :=
  ∑ x, if read x = z then (ψ.ofLp x) ^ 2 else 0

private theorem realBornReadout_tv_le {α : Type*} [Fintype α]
    (ψ φ : EuclideanSpace ℝ α) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (read : α → Option Str) :
    tvDist (realBornReadout ψ read) (realBornReadout φ read) ≤ ‖ψ - φ‖ := by
  let complexState (v : EuclideanSpace ℝ α) (x : α) : ℂ := v.ofLp x
  have hWeight (v : EuclideanSpace ℝ α) : ∑ x, ‖complexState v x‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [complexState, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hDiff : Real.sqrt (∑ x, ‖complexState ψ x - complexState φ x‖ ^ 2) = ‖ψ - φ‖ := by
    have hPoint (x : α) : complexState ψ x - complexState φ x = ((ψ - φ).ofLp x : ℂ) :=
      (Complex.ofReal_sub _ _).symm
    simp_rw [hPoint]
    rw [show (∑ x, ‖((ψ - φ).ofLp x : ℂ)‖ ^ 2) = ‖ψ - φ‖ ^ 2 from hWeight _]
    rw [Real.sqrt_sq (norm_nonneg _)]
  have h := tvDist_born_readout_le (complexState ψ) (complexState φ)
    (by rw [hWeight, hψ, one_pow]) (by rw [hWeight, hφ, one_pow]) read
  rw [hDiff] at h
  unfold realBornReadout
  simpa only [complexState, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

private theorem wordCLM_append_apply {n : ℕ} (a b : List (RealInstr n))
    (ψ : EuclideanSpace ℝ (Qubits n)) :
    RealInstr.wordCLM (a ++ b) ψ = RealInstr.wordCLM b (RealInstr.wordCLM a ψ) := by
  simp only [RealInstr.wordCLM_apply, List.foldl_append]

private theorem wordCLM_flatten_apply {n : ℕ} {α : Type*}
    (steps : List (α × List (RealInstr n))) (ψ : EuclideanSpace ℝ (Qubits n)) :
    RealInstr.wordCLM (steps.map Prod.snd).flatten ψ =
      steps.foldl (fun v p => RealInstr.wordCLM p.2 v) ψ := by
  induction steps generalizing ψ with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.map_cons, List.flatten_cons, List.foldl_cons, wordCLM_append_apply, ih]

private theorem norm_foldl_of_norm_preserving {E α : Type*} [Norm E]
    (A : α → E → E) (steps : List α)
    (hIso : ∀ p ∈ steps, ∀ v, ‖A p v‖ = ‖v‖) (ψ : E) :
    ‖steps.foldl (fun v p => A p v) ψ‖ = ‖ψ‖ := by
  induction steps generalizing ψ with
  | nil => rfl
  | cons p tail ih =>
    rw [List.foldl_cons, ih (fun q hq => hIso q (List.mem_cons_of_mem p hq))]
    exact hIso p List.mem_cons_self ψ

private abbrev RealGateOperator (n : ℕ) :=
  EuclideanSpace ℝ (Qubits n) →L[ℝ] EuclideanSpace ℝ (Qubits n)

/-- Assemble locally synthesized H/CCZ words in circuit order. The output-law error
is at most the sum of the operator-norm errors supplied by synthesis. The readout can
forget the shared phase wire and all other workspace. -/
theorem tvDist_real_synthesized_circuit_le {n : ℕ}
    (steps : List (RealGateOperator n × List (RealInstr n)))
    (ψ : EuclideanSpace ℝ (Qubits n)) (hψ : ‖ψ‖ = 1)
    (hIso : ∀ p ∈ steps, ∀ v, ‖p.1 v‖ = ‖v‖) (read : Qubits n → Option Str) :
    tvDist (realBornReadout (steps.foldl (fun v p => p.1 v) ψ) read)
      (realBornReadout (RealInstr.wordCLM (steps.map Prod.snd).flatten ψ) read) ≤
      (steps.map fun p => ‖p.1 - RealInstr.wordCLM p.2‖).sum := by
  let gates : List (RealGateOperator n × RealGateOperator n) :=
    steps.map fun p => (p.1, RealInstr.wordCLM p.2)
  have hIdeal (p : RealGateOperator n × RealGateOperator n) (hp : p ∈ gates) : ‖p.1‖ ≤ 1 := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => by rw [hIso q hq, one_mul])
  have hSynth (p : RealGateOperator n × RealGateOperator n) (hp : p ∈ gates) : ‖p.2‖ ≤ 1 := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => by rw [RealInstr.norm_wordCLM_apply, one_mul])
  have hCloseness := norm_gateSequence_sub_le gates ψ ψ hψ.le hIdeal hSynth
  simp only [gates, List.foldl_map, List.map_map, sub_self, norm_zero, zero_add] at hCloseness
  rw [← wordCLM_flatten_apply steps ψ] at hCloseness
  let ideal := steps.foldl (fun v p => p.1 v) ψ
  let word := (steps.map Prod.snd).flatten
  have hNormIdeal : ‖ideal‖ = 1 :=
    (norm_foldl_of_norm_preserving (fun p : RealGateOperator n × List (RealInstr n) => p.1)
      steps hIso ψ).trans hψ
  have hNormWord : ‖RealInstr.wordCLM word ψ‖ = 1 :=
    (RealInstr.norm_wordCLM_apply word ψ).trans hψ
  exact (realBornReadout_tv_le ideal (RealInstr.wordCLM word ψ) hNormIdeal hNormWord read).trans
    hCloseness

private theorem sum_map_le_nsmul_length {α M : Type*} [AddCommMonoid M] [Preorder M]
    [AddLeftMono M] (xs : List α) (f : α → M) (bound : M)
    (h : ∀ x ∈ xs, f x ≤ bound) :
    (xs.map f).sum ≤ xs.length • bound := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_nsmul, one_nsmul]
    rw [add_comm (_ • bound) bound]
    exact add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- A per-gate synthesis guarantee yields one H/CCZ word with the accumulated size and error
bounds. A Solovay–Kitaev compiler can supply `hSynthesis` with a length bound at the chosen
operator-norm tolerance. -/
theorem exists_real_synthesized_circuit {n : ℕ}
    (gates : List (RealGateOperator n)) (ψ : EuclideanSpace ℝ (Qubits n)) (hψ : ‖ψ‖ = 1)
    (hIso : ∀ A ∈ gates, ∀ v, ‖A v‖ = ‖v‖) (read : Qubits n → Option Str)
    (maxLength : ℕ) (tolerance : ℝ)
    (hSynthesis : ∀ A ∈ gates, ∃ word : List (RealInstr n),
      word.length ≤ maxLength ∧ ‖A - RealInstr.wordCLM word‖ ≤ tolerance) :
    ∃ word : List (RealInstr n), word.length ≤ gates.length * maxLength ∧
      tvDist (realBornReadout (gates.foldl (fun v A => A v) ψ) read)
        (realBornReadout (RealInstr.wordCLM word ψ) read) ≤ gates.length * tolerance := by
  have hSelected : ∃ steps : List (RealGateOperator n × List (RealInstr n)),
      steps.map Prod.fst = gates ∧
      ∀ p ∈ steps, p.2.length ≤ maxLength ∧ ‖p.1 - RealInstr.wordCLM p.2‖ ≤ tolerance := by
    clear hIso
    induction gates with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons A tail ih =>
      obtain ⟨word, hLen, hErr⟩ := hSynthesis A List.mem_cons_self
      obtain ⟨steps, hMap, hBounds⟩ := ih (fun B hB => hSynthesis B (List.mem_cons_of_mem A hB))
      refine ⟨(A, word) :: steps, by simp only [List.map_cons, hMap], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hLen, hErr⟩
      · exact hBounds p hp
  obtain ⟨steps, hAligned, hBounds⟩ := hSelected
  have hLength : steps.length = gates.length := by
    simpa only [List.length_map] using congrArg List.length hAligned
  have hStepIso (p : RealGateOperator n × List (RealInstr n)) (hp : p ∈ steps)
      (v : EuclideanSpace ℝ (Qubits n)) : ‖p.1 v‖ = ‖v‖ := by
    apply hIso
    rw [← hAligned]
    exact List.mem_map_of_mem hp
  refine ⟨(steps.map Prod.snd).flatten, ?_, ?_⟩
  · simp only [List.length_flatten, List.map_map, Function.comp_def]
    simpa only [hLength, Nat.nsmul_eq_mul] using sum_map_le_nsmul_length steps
      (fun p => p.2.length) maxLength (fun p hp => (hBounds p hp).1)
  · rw [← hAligned, List.foldl_map, List.length_map]
    refine (tvDist_real_synthesized_circuit_le steps ψ hψ hStepIso read).trans ?_
    simpa only [nsmul_eq_mul] using sum_map_le_nsmul_length steps
      (fun p => ‖p.1 - RealInstr.wordCLM p.2‖) tolerance (fun p hp => (hBounds p hp).2)


/-- Identify the last qubit as the phase wire of a realified circuit. -/
def phaseWireBasisEquiv (n : ℕ) : Qubits (n + 1) ≃ Qubits n × Bool where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun x := Fin.snoc x.1 x.2
  left_inv := Fin.snoc_init_self
  right_inv x := by simp

/-- A realified target instruction as a Euclidean operator on the enlarged register. -/
noncomputable def realifiedGateCLM {n : ℕ} (g : Instr n) : RealGateOperator (n + 1) :=
  Matrix.toEuclideanCLM (n := Qubits (n + 1)) (𝕜 := ℝ) ((realifyMatrix (instrMatrix g)).submatrix
    (phaseWireBasisEquiv n) (phaseWireBasisEquiv n))

private noncomputable def realifiedStateVec {n : ℕ} (ψ : QState n) :
    EuclideanSpace ℝ (Qubits (n + 1)) :=
  WithLp.toLp 2 (realifyState ψ ∘ phaseWireBasisEquiv n)

private theorem realifiedGateCLM_realifiedStateVec {n : ℕ} (g : Instr n) (ψ : QState n) :
    realifiedGateCLM g (realifiedStateVec ψ) = realifiedStateVec (g.apply ψ) := by
  apply WithLp.ofLp_injective 2
  funext x
  let e := phaseWireBasisEquiv n
  let U := realifyMatrix (instrMatrix g)
  change (∑ y, U (e x) (e y) * realifyState ψ (e y)) = realifyState (g.apply ψ) (e x)
  rw [Fintype.sum_equiv e _ (fun p => U (e x) p * realifyState ψ p) (fun _ => rfl)]
  change (U *ᵥ realifyState ψ) (e x) = _
  rw [realifyMatrix_mulVec, instrMatrix_mulVec]

private theorem norm_sq_realifiedStateVec {n : ℕ} (ψ : QState n) :
    ‖realifiedStateVec ψ‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ x, (realifyState ψ (phaseWireBasisEquiv n x)) ^ 2) = _
  rw [Fintype.sum_equiv (phaseWireBasisEquiv n) _ (fun p => (realifyState ψ p) ^ 2)
    (fun _ => rfl), Fintype.sum_prod_type]
  simp only [realifyState_marginal]

private theorem realifiedStateVec_surjective {n : ℕ} :
    Function.Surjective (@realifiedStateVec n) := by
  intro v
  let e := phaseWireBasisEquiv n
  refine ⟨fun x => ⟨v.ofLp (e.symm (x, false)), v.ofLp (e.symm (x, true))⟩, ?_⟩
  apply WithLp.ofLp_injective 2
  funext x
  change (if (e x).2 then v.ofLp (e.symm ((e x).1, true))
    else v.ofLp (e.symm ((e x).1, false))) = v.ofLp x
  cases h : e x with
  | mk bits phase =>
    have hx : e.symm (bits, phase) = x := by rw [← h, Equiv.symm_apply_apply]
    cases phase <;> simpa only [Bool.false_eq_true, if_false, if_true] using hx ▸ rfl

theorem norm_realifiedGateCLM_apply {n : ℕ} (g : Instr n)
    (v : EuclideanSpace ℝ (Qubits (n + 1))) : ‖realifiedGateCLM g v‖ = ‖v‖ := by
  obtain ⟨ψ, rfl⟩ := realifiedStateVec_surjective v
  rw [realifiedGateCLM_realifiedStateVec]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_realifiedStateVec, norm_sq_realifiedStateVec]
  exact runLayered_preserves_born_weight [[g]] ψ

private theorem foldl_realifiedLayer {n : ℕ} (l : List (Instr n)) (ψ : QState n) :
    l.foldl (fun v g => realifiedGateCLM g v) (realifiedStateVec ψ) =
      realifiedStateVec (runLayer l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    rw [List.foldl_cons, realifiedGateCLM_realifiedStateVec, ih]
    rfl

private theorem foldl_realifiedCircuit {n : ℕ} (c : Layered n) (ψ : QState n) :
    (c.flatten.map realifiedGateCLM).foldl (fun v A => A v) (realifiedStateVec ψ) =
      realifiedStateVec (runLayered c ψ) := by
  rw [List.foldl_map]
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    rw [List.flatten_cons, List.foldl_append, foldl_realifiedLayer, ih]
    rfl

/-- Read the target's output wires and discard the phase wire. -/
def TargetCircuit.readRealOutput (C : TargetCircuit) (x : Qubits (C.n + 1)) : Option Str :=
  some (List.ofFn fun j => (phaseWireBasisEquiv C.n x).1 (C.outW.get j))

private theorem realBornReadout_reference (C : TargetCircuit) :
    realBornReadout (realifiedStateVec (runLayered C.circ (zeroState C.n))) C.readRealOutput =
      C.pushSome := by
  let ψ := runLayered C.circ (zeroState C.n)
  funext z
  have hSum : realBornReadout (realifiedStateVec ψ) C.readRealOutput z =
      ∑ x : Qubits C.n, if some (List.ofFn fun j => x (C.outW.get j)) = z then ‖ψ x‖ ^ 2 else 0 := by
    unfold realBornReadout
    change (∑ x, if some (List.ofFn fun j => (phaseWireBasisEquiv C.n x).1
      (C.outW.get j)) = z then (realifyState ψ (phaseWireBasisEquiv C.n x)) ^ 2 else 0) = _
    rw [Fintype.sum_equiv (phaseWireBasisEquiv C.n) _ (fun p =>
      if some (List.ofFn fun j => p.1 (C.outW.get j)) = z then (realifyState ψ p) ^ 2 else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : some (List.ofFn fun j => x (C.outW.get j)) = z
    · simpa only [if_pos hx] using realifyState_marginal ψ x
    · simp only [if_neg hx, Finset.sum_const_zero]
  change realBornReadout (realifiedStateVec ψ) C.readRealOutput z = C.pushSome z
  rw [hSum]
  cases z with
  | none => simp [TargetCircuit.pushSome]
  | some s =>
    simp only [TargetCircuit.pushSome, Option.some.injEq]
    by_cases hs : ∃ y : Qubits C.outW.length, List.ofFn y = s
    · obtain ⟨y, rfl⟩ := hs
      simp only [List.ofFn_inj, Fintype.sum_ite_eq', TargetCircuit.outputDist]
      congr 1
      funext x
      simp only [funext_iff, ψ]
    · push Not at hs
      simp only [if_neg (hs _), Finset.sum_const_zero]

private theorem norm_realifiedZero (n : ℕ) : ‖realifiedStateVec (zeroState n)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_realifiedStateVec]
  simp [zeroState, apply_ite]

private theorem ofLp_realifiedZero (n : ℕ) :
    (realifiedStateVec (zeroState n)).ofLp = fun x => if x = (fun _ => false) then 1 else 0 := by
  let e := phaseWireBasisEquiv n
  funext x
  change realifyState (zeroState n) (e x) = _
  rw [realifyState_zeroState]
  have hE : e (fun _ => false) = ((fun _ => false), false) := rfl
  have hEq : (e x).1 = (fun _ => false) ∧ (e x).2 = false ↔ x = fun _ => false := by
    rw [← Prod.mk.injEq, ← hE, Equiv.apply_eq_iff_eq]
  exact if_congr hEq rfl rfl

/-- An H/CCZ synthesis guarantee for the realified instructions approximates the target's
measured output law from the all-zero input, with one extra phase wire. -/
theorem TargetCircuit.exists_real_compilation (C : TargetCircuit) (maxLength : ℕ) (tolerance : ℝ)
    (hSynthesis : ∀ g ∈ C.circ.flatten, ∃ word : List (RealInstr (C.n + 1)),
      word.length ≤ maxLength ∧ ‖realifiedGateCLM g - RealInstr.wordCLM word‖ ≤ tolerance) :
    ∃ word : List (RealInstr (C.n + 1)), word.length ≤ C.circ.flatten.length * maxLength ∧
      tvDist C.pushSome
        (fun z => ∑ x, if C.readRealOutput x = z then
          (RealInstr.run word (fun _ => false) x) ^ 2 else 0) ≤ C.circ.flatten.length * tolerance := by
  let gates := C.circ.flatten.map realifiedGateCLM
  have hIso (A : RealGateOperator (C.n + 1)) (hA : A ∈ gates)
      (v : EuclideanSpace ℝ (Qubits (C.n + 1))) : ‖A v‖ = ‖v‖ := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hA
    exact norm_realifiedGateCLM_apply g v
  have hSynth (A : RealGateOperator (C.n + 1)) (hA : A ∈ gates) :
      ∃ word : List (RealInstr (C.n + 1)),
        word.length ≤ maxLength ∧ ‖A - RealInstr.wordCLM word‖ ≤ tolerance := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    exact hSynthesis g hg
  obtain ⟨word, hLength, hTV⟩ := exists_real_synthesized_circuit gates
    (realifiedStateVec (zeroState C.n)) (norm_realifiedZero C.n) hIso C.readRealOutput
    maxLength tolerance hSynth
  refine ⟨word, by simpa only [gates, List.length_map] using hLength, ?_⟩
  dsimp only [gates] at hTV
  rw [foldl_realifiedCircuit, realBornReadout_reference, RealInstr.wordCLM_apply,
    List.length_map] at hTV
  unfold realBornReadout at hTV
  simpa only [WithLp.ofLp_toLp, ofLp_realifiedZero, RealInstr.run] using hTV


/-- Split an ambient basis state by an injective choice of acted-on wires. -/
noncomputable def wireSubsetBasisEquiv {m n : ℕ} (wires : Fin m ↪ Fin n) :
    Qubits n ≃ Qubits m × ({j : Fin n // j ∉ Set.range wires} → Bool) := by
  classical
  refine {
    toFun := fun x => (fun j => x (wires j), fun j => x j.1)
    invFun := fun p i => if h : i ∈ Set.range wires then p.1 (Classical.choose h) else p.2 ⟨i,h⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro x
    funext i
    dsimp only
    split
    · rename_i h
      rw [Classical.choose_spec h]
    · rfl
  · intro p
    apply Prod.ext
    · funext j
      change (if h : wires j ∈ Set.range wires then p.1 (Classical.choose h)
        else p.2 ⟨wires j,h⟩) = p.1 j
      have hj : wires j ∈ Set.range wires := ⟨j, rfl⟩
      rw [dif_pos hj]
      exact congrArg p.1 (wires.injective (Classical.choose_spec hj))
    · funext j
      exact dif_neg j.property

private theorem wireSubsetBasisEquiv_symm_update {m n : ℕ} (wires : Fin m ↪ Fin n)
    (x : Qubits n) (i : Fin m) (b : Bool) :
    let e := wireSubsetBasisEquiv wires
    e.symm (Function.update (e x).1 i b, (e x).2) = Function.update x (wires i) b := by
  dsimp only
  let e := wireSubsetBasisEquiv wires
  apply e.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    change Function.update (fun j => x (wires j)) i b j =
      Function.update x (wires i) b (wires j)
    by_cases h : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne h, Function.update_of_ne (wires.injective.ne h)]
  · funext j
    change x j.1 = Function.update x (wires i) b j.1
    rw [Function.update_of_ne (fun h => j.property ⟨i, h.symm⟩)]

namespace RealInstr

/-- Rename the acted-on wires along an injection into a larger register. -/
def embed {m n : ℕ} (wires : Fin m ↪ Fin n) : RealInstr m → RealInstr n
  | .h i => .h (wires i)
  | .ccz i j k => .ccz (wires i) (wires j) (wires k)

/-- The real matrix of a single gate. -/
noncomputable def matrix {n : ℕ} : RealInstr n → Matrix (Qubits n) (Qubits n) ℝ
  | .h i => hadamardMatrix i
  | .ccz i j k => cczMatrix i j k

theorem mulVec_matrix {n : ℕ} (g : RealInstr n) (v : Qubits n → ℝ) :
    g.matrix *ᵥ v = g.apply v := by
  cases g
  · apply mulVec_hadamardMatrix
  · apply mulVec_cczMatrix

theorem toEuclideanCLM_matrix {n : ℕ} (g : RealInstr n) :
    Matrix.toEuclideanCLM (n := Qubits n) (𝕜 := ℝ) g.matrix = g.toCLM := by
  apply ContinuousLinearMap.ext
  intro v
  rw [toCLM_apply]
  change WithLp.toLp 2 (g.matrix *ᵥ v.ofLp) = _
  rw [mulVec_matrix]

/-- Relabeling the instructions agrees with adjoining spectator identities to their matrices. -/
theorem matrix_embed {m n : ℕ} (wires : Fin m ↪ Fin n) (g : RealInstr m) :
    (g.embed wires).matrix = localMatrixWithSpectators (wireSubsetBasisEquiv wires) g.matrix := by
  classical
  apply Matrix.mulVec_injective
  funext v x
  rw [localMatrixWithSpectators_mulVec, mulVec_matrix, mulVec_matrix]
  let e := wireSubsetBasisEquiv wires
  let vSlice (a : Qubits m) := v (e.symm (a, (e x).2))
  change (g.embed wires).apply v x = g.apply vSlice (e x).1
  have hFst (i : Fin m) : (e x).1 i = x (wires i) := rfl
  have hAt : vSlice (e x).1 = v x := congrArg v (e.symm_apply_apply x)
  have hUpdate (i : Fin m) (b : Bool) :
      vSlice (Function.update (e x).1 i b) = v (Function.update x (wires i) b) :=
    congrArg v (wireSubsetBasisEquiv_symm_update wires x i b)
  cases g <;> simp only [embed, apply, hFst, hAt, hUpdate]

/-- Evaluate the matrix of a real gate word in execution order. -/
noncomputable def wordMatrix {n : ℕ} : List (RealInstr n) → Matrix (Qubits n) (Qubits n) ℝ
  | [] => 1
  | g :: tail => wordMatrix tail * g.matrix

theorem toEuclideanCLM_wordMatrix {n : ℕ} (word : List (RealInstr n)) :
    Matrix.toEuclideanCLM (n := Qubits n) (𝕜 := ℝ) (wordMatrix word) = wordCLM word := by
  induction word with
  | nil => exact map_one _
  | cons g tail ih =>
    simp only [wordMatrix, map_mul, ih, toEuclideanCLM_matrix]
    rfl

theorem wordMatrix_embed {m n : ℕ} (wires : Fin m ↪ Fin n) (word : List (RealInstr m)) :
    wordMatrix (word.map (embed wires)) =
      localMatrixWithSpectators (wireSubsetBasisEquiv wires) (wordMatrix word) := by
  induction word with
  | nil => exact (localMatrixWithSpectators_one (wireSubsetBasisEquiv wires)).symm
  | cons g tail ih =>
    simp only [List.map_cons, wordMatrix, ih, matrix_embed, localMatrixWithSpectators_mul]

/-- A local H/CCZ synthesis result gives the same error bound on the selected ambient wires. -/
theorem opNorm_embedded_word_error_le {m n : ℕ} (wires : Fin m ↪ Fin n)
    (A : Matrix (Qubits m) (Qubits m) ℝ) (word : List (RealInstr m)) :
    ‖Matrix.toEuclideanCLM (n := Qubits n) (𝕜 := ℝ)
          (localMatrixWithSpectators (wireSubsetBasisEquiv wires) A) -
        wordCLM (word.map (embed wires))‖ ≤
      ‖Matrix.toEuclideanCLM (n := Qubits m) (𝕜 := ℝ) A - wordCLM word‖ := by
  rw [← toEuclideanCLM_wordMatrix, ← toEuclideanCLM_wordMatrix, wordMatrix_embed]
  exact opNorm_sub_localMatrixWithSpectators_le (wireSubsetBasisEquiv wires) A (wordMatrix word)

end RealInstr

/-- Three-wire synthesis suffices for the target output law once each realified instruction
is presented on those wires with identity on the spectators. -/
theorem TargetCircuit.exists_real_compilation_of_three_wire_synthesis
    (C : TargetCircuit) (maxLength : ℕ) (tolerance : ℝ)
    (hLocal : ∀ g ∈ C.circ.flatten, ∃ (wires : Fin 3 ↪ Fin (C.n + 1))
        (A : Matrix (Qubits 3) (Qubits 3) ℝ) (word : List (RealInstr 3)),
      realifiedGateCLM g = Matrix.toEuclideanCLM (n := Qubits (C.n + 1)) (𝕜 := ℝ)
        (localMatrixWithSpectators (wireSubsetBasisEquiv wires) A) ∧
      word.length ≤ maxLength ∧
        ‖Matrix.toEuclideanCLM (n := Qubits 3) (𝕜 := ℝ) A - RealInstr.wordCLM word‖ ≤ tolerance) :
    ∃ word : List (RealInstr (C.n + 1)), word.length ≤ C.circ.flatten.length * maxLength ∧
      tvDist C.pushSome
        (fun z => ∑ x, if C.readRealOutput x = z then
          (RealInstr.run word (fun _ => false) x) ^ 2 else 0) ≤ C.circ.flatten.length * tolerance := by
  apply C.exists_real_compilation maxLength tolerance
  intro g hg
  obtain ⟨wires, A, word, hEmbed, hLength, hError⟩ := hLocal g hg
  refine ⟨word.map (RealInstr.embed wires), by simpa only [List.length_map] using hLength, ?_⟩
  rw [hEmbed]
  exact (RealInstr.opNorm_embedded_word_error_le wires A word).trans hError

end QSampVerif
