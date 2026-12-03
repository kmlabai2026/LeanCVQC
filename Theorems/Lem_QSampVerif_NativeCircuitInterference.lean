import Theorems.Lem_QSampVerif_NativeCircuitChoice
import Theorems.Lem_QSampVerif_NativeForgottenCHSH
import Definitions.QSampVerif_SteaneEncoderCorrectness

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket

private def choiceHadamard {n : ℕ} : Layered (n + 1 + 1) :=
  Steane.embedCircuit (coreWire (n + 1) 1) [[.h 0]]

/-- A native circuit tests one quarter of the squared difference between two
native circuit actions, with the same length of workspace for both choices. -/
def nativeDifferenceTest {n : ℕ} (a b : Layered n) : Layered (n + 1 + 1) :=
  choiceHadamard ++ nativeCircuitChoice a b ++ choiceHadamard

theorem nativeDifferenceTest_numInstr_le {n : ℕ} (a b : Layered n) :
    numInstr (nativeDifferenceTest a b) ≤ 75 * (numInstr a + numInstr b) + 4 := by
  have hApp (u v : Layered (n + 1 + 1)) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hG := nativeCircuitChoice_numInstr_le a b
  have hH : numInstr (choiceHadamard (n := n)) = 1 :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (by rfl)
  simp only [nativeDifferenceTest, hApp, hH]
  omega

private theorem choiceHadamard_run {n : ℕ} (φ : QState (n + 1)) :
    runLayered choiceHadamard (choiceFresh φ) = choiceFresh (runLayered [[.h 0]] φ) :=
  withPacket_embed _ _ _

private theorem controlOne_event {n : ℕ} (φ : QState (n + 1)) :
    (∑ y : Qubits (n + 1), if y 0 then ‖φ y‖ ^ 2 else 0) = bornWeight (fun x => φ (controlCons true x)) := by
  have h := Fintype.sum_equiv (controlSplit n)
    (fun y => if y 0 then ‖φ y‖ ^ 2 else 0)
    (fun p => if p.1 then ‖φ (controlCons p.1 p.2)‖ ^ 2 else 0)
    (by intro y; simp [controlSplit, controlCons, Fin.cons_self_tail])
  rw [h, Fintype.sum_prod_type]
  simp [bornWeight]

private noncomputable def rootScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem rootScale_square : rootScale ^ 2 = (1 / 2 : ℂ) := by
  unfold rootScale
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem firstInterferencePulse {n : ℕ} (ψ : QState n) (b : Bool) :
    (fun x => runLayered [[.h 0]] (zeroControlInput ψ) (controlCons b x)) = rootScale • ψ := by
  funext x
  rw [controlHadamard_run]
  cases b <;> simp [hadamard, zeroControlInput, controlCons, rootScale, Pi.smul_apply, smul_eq_mul]

/-- The squared-difference test applies to arbitrary input amplitudes and any
two native gate sequences, including sequences of measured-response reflections. -/
theorem nativeDifferenceTest_value {n : ℕ} (a b : Layered n) (ψ : QState n) :
    (∑ x : Qubits (n + 1 + 1), if x (coreWire (n + 1) 1 0) then
      ‖runLayered (nativeDifferenceTest a b) (choiceFresh (zeroControlInput ψ)) x‖ ^ 2 else 0) =
      (1 / 4 : ℝ) * bornWeight (runLayered a ψ - runLayered b ψ) := by
  have hApp (u v : Layered (n + 1 + 1)) (φ : QState (n + 1 + 1)) :
      runLayered (u ++ v) φ = runLayered v (runLayered u φ) := List.foldl_append
  let θ := runLayered [[Instr.h (0 : Fin (n + 1))]] (zeroControlInput ψ)
  let φ : QState (n + 1) := fun z => runLayered (if z 0 then b else a)
    (fun x => θ (controlCons (z 0) x)) (Fin.tail z)
  have hBefore (c : Bool) : (fun x => φ (controlCons c x)) =
      rootScale • runLayered (if c then b else a) ψ := by
    funext x
    have hx : φ (controlCons c x) = runLayered (if c then b else a) (fun y => θ (controlCons c y)) x := rfl
    rw [hx, show (fun y => θ (controlCons c y)) = rootScale • ψ from firstInterferencePulse ψ c,
      Steane.runLayered_smul]
  have hAfter : (fun x => runLayered [[.h 0]] φ (controlCons true x)) =
      (1 / 2 : ℂ) • (runLayered a ψ - runLayered b ψ) := by
    funext x
    rw [controlHadamard_run, Fintype.sum_bool]
    rw [show φ (controlCons false x) = (rootScale • runLayered a ψ) x from congrFun (hBefore false) x,
      show φ (controlCons true x) = (rootScale • runLayered b ψ) x from congrFun (hBefore true) x]
    have h1 : hadamard true false = rootScale := by simp [hadamard, rootScale]
    have h2 : hadamard true true = -rootScale := by simp [hadamard, rootScale]
    rw [h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    linear_combination (runLayered a ψ x - runLayered b ψ x) * rootScale_square
  simp only [nativeDifferenceTest, hApp, choiceHadamard_run, nativeCircuitChoice_run]
  change (∑ x : Qubits (n + 1 + 1), if (x ∘ coreWire (n + 1) 1) 0 then
      ‖withPacket (runLayered [[.h 0]] φ) (fun _ => false) x‖ ^ 2 else 0) = _
  rw [withPacket_event (runLayered [[.h 0]] φ) (fun _ => false) (fun x => x 0), controlOne_event, hAfter]
  have hNorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, hNorm, mul_pow, Finset.mul_sum]
  norm_num

/-- Coherent forgetting of an earlier report before the difference test. The
copied outcomes form a reference register unused by either native continuation. -/
def nativeForgottenDifferenceTest {n : ℕ} (out : List (Fin n)) (a b : Layered n) :
    Layered (n + out.length + 1 + 1) :=
  nativeDifferenceTest (NativeForgottenReport.runWithForgottenReport out a)
    (NativeForgottenReport.runWithForgottenReport out b)

theorem nativeForgottenDifferenceTest_numInstr_le {n : ℕ} (out : List (Fin n)) (a b : Layered n) :
    numInstr (nativeForgottenDifferenceTest out a b) ≤ 75 * (2 * out.length + (numInstr a + numInstr b)) + 4 := by
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hCopy := NativeForgottenReport.copyReport_gate_count out
  have h := nativeDifferenceTest_numInstr_le (NativeForgottenReport.runWithForgottenReport out a)
    (NativeForgottenReport.runWithForgottenReport out b)
  simp only [nativeForgottenDifferenceTest, NativeForgottenReport.runWithForgottenReport, hApp,
    NativeRoutedLookup.embedCircuit_numInstr] at h ⊢
  omega

theorem nativeForgottenDifferenceTest_value {n : ℕ} (out : List (Fin n)) (a b : Layered n) (ψ : QState n) :
    (∑ x : Qubits (n + out.length + 1 + 1), if x (coreWire (n + out.length + 1) 1 0) then
      ‖runLayered (nativeForgottenDifferenceTest out a b)
        (choiceFresh (zeroControlInput (NativeForgottenReport.freshReport out ψ))) x‖ ^ 2 else 0) =
      (1 / 4 : ℝ) * ∑ r : Qubits out.length, bornWeight
        (runLayered a (project out r ψ) - runLayered b (project out r ψ)) := by
  rw [nativeForgottenDifferenceTest, nativeDifferenceTest_value]
  congr 1
  let split : Qubits (n + out.length) ≃ Qubits n × Qubits out.length :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let f (p : Qubits n × Qubits out.length) : ℝ :=
    ‖runLayered a (project out p.2 ψ) p.1 - runLayered b (project out p.2 ψ) p.1‖ ^ 2
  simp only [bornWeight, Pi.sub_apply, NativeForgottenReport.runWithForgottenReport_fiber]
  rw [Fintype.sum_equiv split _ f (by intro x; rfl), Fintype.sum_prod_type, Finset.sum_comm]

end QSampVerif
