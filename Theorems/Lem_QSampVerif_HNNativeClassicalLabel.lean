import Theorems.Lem_QSampVerif_HNNativeLabelIdeal

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePauliTag
open scoped Matrix

/-- Native phase words erase interference between different answer values
when their independently uniform choice bits are forgotten. -/
def reportPhaseWord {m : ℕ} : {k : ℕ} → (Fin k → Fin m) → Qubits k → Layered m
  | 0, _, _ => []
  | _ + 1, e, r =>
      (if r 0 then bitPhaseWord (e 0) else []) ++ reportPhaseWord (fun j => e j.succ) (Fin.tail r)

theorem reportPhaseWord_size {m k : ℕ} (e : Fin k → Fin m) (r : Qubits k) :
    numInstr (reportPhaseWord e r) ≤ 2 * k := by
  induction k with
  | zero => simp [reportPhaseWord, numInstr]
  | succ k ih =>
    have h := ih (fun j => e j.succ) (Fin.tail r)
    have hAdd (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
    have hPhase : numInstr (if r 0 then bitPhaseWord (e 0) else []) ≤ 2 := by
      split <;> simp [bitPhaseWord, numInstr]
    rw [reportPhaseWord, hAdd]
    omega

noncomputable def dephaseReport {m : ℕ} : {k : ℕ} → (Fin k → Fin m) →
    Matrix (Qubits m) (Qubits m) ℂ → Matrix (Qubits m) (Qubits m) ℂ
  | 0, _ => id
  | _ + 1, e => fun ρ =>
      dephaseReport (fun j => e j.succ) (fairNativeWord (bitPhaseWord (e 0)) ρ)

theorem dephaseReport_apply {m k : ℕ} (e : Fin k → Fin m)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) (x y : Qubits m) :
    dephaseReport e ρ x y = if x ∘ e = y ∘ e then ρ x y else 0 := by
  classical
  induction k generalizing ρ with
  | zero =>
    have h : x ∘ e = y ∘ e := funext fun i => i.elim0
    simp [dephaseReport, h]
  | succ k ih =>
    let e' : Fin k → Fin m := fun j => e j.succ
    change dephaseReport e' (fairNativeWord (bitPhaseWord (e 0)) ρ) x y = _
    rw [ih, nativeBitDephase_apply]
    dsimp only [e']
    have he : x ∘ e = y ∘ e ↔ x (e 0) = y (e 0) ∧
        x ∘ (fun j : Fin k => e j.succ) = y ∘ (fun j : Fin k => e j.succ) := by
      constructor
      · intro h
        exact ⟨congrFun h 0, funext fun j => congrFun h j.succ⟩
      · rintro ⟨h₀, ht⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h₀
        · exact congrFun ht j
    by_cases h₀ : x (e 0) = y (e 0) <;>
      by_cases ht : x ∘ (fun j : Fin k => e j.succ) = y ∘ (fun j : Fin k => e j.succ) <;>
      simp [he, h₀, ht]

private theorem sum_controlSplit {k : ℕ} {E : Type*} [AddCommMonoid E] (f : Qubits (k + 1) → E) :
    (∑ r, f r) = ∑ b : Bool, ∑ r : Qubits k, f (controlCons b r) := by
  let g (p : Bool × Qubits k) := f (controlCons p.1 p.2)
  have h := Fintype.sum_equiv (controlSplit k).symm g f (fun _ => rfl)
  exact h.symm.trans (Fintype.sum_prod_type g)

/-- Averaging the literal native phase circuits equals computational-basis
dephasing of the specified report register, for arbitrary input matrices. -/
theorem reportPhaseWord_average {m k : ℕ} (e : Fin k → Fin m)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) :
    ((1 / 2 : ℝ) ^ k) • ∑ r : Qubits k, nativeWordChannel (reportPhaseWord e r) ρ =
      dephaseReport e ρ := by
  classical
  induction k generalizing ρ with
  | zero =>
    simp [dephaseReport, reportPhaseWord]
  | succ k ih =>
    rw [sum_controlSplit, dephaseReport]
    let e' : Fin k → Fin m := fun j => e j.succ
    let g (b : Bool) := if b then nativeWordChannel (bitPhaseWord (e 0)) ρ else ρ
    have hTerm (b : Bool) (r : Qubits k) :
        nativeWordChannel (reportPhaseWord e (controlCons b r)) ρ =
          nativeWordChannel (reportPhaseWord e' r) (g b) := by
      change nativeWordChannel ((if b then bitPhaseWord (e 0) else []) ++ reportPhaseWord e' r) ρ = _
      rw [nativeWordChannel_append, LinearMap.comp_apply]
      cases b <;> simp [g]
    simp only [hTerm]
    rw [Finset.sum_comm]
    simp only [← map_sum]
    rw [pow_succ, ← smul_smul, Finset.smul_sum]
    simp only [← map_smul]
    have hFair : (1 / 2 : ℝ) • ∑ b : Bool, g b = fairNativeWord (bitPhaseWord (e 0)) ρ := by
      simp [g, fairNativeWord, add_comm]
    rw [ih, hFair]

/-- The literal circuit indexed by coins for a newly classical reconstructed
answer, followed by any continuation written for the physical retained layout. -/
def classicalReconstructionWord {n : ℕ} (axes : Fin 9 → Axis) (r : Qubits 9)
    (c : Layered (regularTagWidth n)) : Layered (regularTagWidth n) :=
  (reconstructionCircuit (retainedLabelLayout n) axes ++ reportPhaseWord (retainedLabelLayout n).report r) ++ c

theorem classicalReconstructionWord_size {n : ℕ} (axes : Fin 9 → Axis) (r : Qubits 9)
    (c : Layered (regularTagWidth n)) :
    numInstr (classicalReconstructionWord axes r c) ≤ 48771 + numInstr c := by
  have h := reconstructionCircuit_size_le (retainedLabelLayout n) axes
  have hPhase := reportPhaseWord_size (retainedLabelLayout n).report r
  have hAdd (a b : Layered (regularTagWidth n)) : numInstr (a ++ b) = numInstr a + numInstr b := by
    simp [numInstr]
  simp only [classicalReconstructionWord, hAdd]
  omega

/-- The density on the native physical layout after writing a fresh report
and forgetting its phase coins. -/
noncomputable def classicalReconstruction {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  dephaseReport (retainedLabelLayout n).report
    (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ)

theorem classicalReconstruction_apply {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (x y : Qubits (regularTagWidth n)) :
    classicalReconstruction axes ρ x y =
      if x ∘ (retainedLabelLayout n).report = y ∘ (retainedLabelLayout n).report then
        nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ x y else 0 :=
  dephaseReport_apply _ _ _ _

/-- Reading any one newly classical answer gives the same projected
density as the ideal source measurement, with the answer slots reset. -/
theorem classicalReconstruction_branch {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    retainedAnswerBlock v (classicalReconstruction axes ρ) = P * retainedLayoutMatrix ρ * P := by
  have hSame : retainedReportDensity v (classicalReconstruction axes ρ) =
      retainedReportDensity v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) := by
    ext p q
    simp only [retainedReportDensity, Matrix.submatrix_apply, classicalReconstruction_apply]
    have he (z : Qubits (regularTagWidth n)) :
        Steane.replaceBits (retainedLabelLayout n).report z v ∘ (retainedLabelLayout n).report = v := by
      funext j
      exact Steane.replaceBits_inside _ _ _ j
    simp only [he, if_true]
  have hEq : retainedAnswerBlock v (classicalReconstruction axes ρ) =
      retainedAnswerBlock v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) := by
    unfold retainedAnswerBlock
    rw [hSame]
  rw [hEq]
  exact retainedAnswerBlock_projector axes v ρ hρ

/-- The random native reconstruction implements the exact classical report
channel in any subsequent native acceptance experiment. -/
theorem classicalReconstruction_acceptance {n : ℕ} (axes : Fin 9 → Axis)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ((1 / 2 : ℝ) ^ 9) * ∑ r : Qubits 9, nativeWordReadout (classicalReconstructionWord axes r c) answer ρ =
      nativeWordReadout c answer (classicalReconstruction axes ρ) := by
  unfold classicalReconstruction
  rw [← reportPhaseWord_average]
  simp only [classicalReconstructionWord, nativeWordReadout_append, nativeWordChannel_append,
    LinearMap.comp_apply, map_smul, map_sum, smul_eq_mul]

/-- If the native comparisons are secure for every choice of reconstruction
coins, they remain secure after making its fresh label classical. -/
theorem classicalReconstruction_acceptance_abs_le {n : ℕ} (axes : Fin 9 → Axis)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (Δ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) (ε : ℝ)
    (h : ∀ r : Qubits 9, |nativeWordReadout (classicalReconstructionWord axes r c) answer Δ| ≤ ε) :
    |nativeWordReadout c answer (classicalReconstruction axes Δ)| ≤ ε := by
  rw [← classicalReconstruction_acceptance, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ 9) * ∑ r : Qubits 9,
        |nativeWordReadout (classicalReconstructionWord axes r c) answer Δ| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((1 / 2 : ℝ) ^ 9) * ∑ _r : Qubits 9, ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => h r) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Qubits, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
      norm_num
      ring

end QSampVerif.HNTest.NativeLabel
