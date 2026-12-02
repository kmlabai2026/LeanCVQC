import Theorems.Lem_QSampVerif_NativeResponse
import Theorems.Lem_QSampVerif_CompiledSwitching

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Read a parity from the indicated positions of an actual response string. -/
def parityReport (mask : List ℕ) (r : Str) : Bool :=
  mask.foldr (fun j b => xor (r.getD j false) b) false

private theorem answerSign_xor (x y : Bool) : answerSign (xor x y) = answerSign x * answerSign y := by
  cases x <;> cases y <;> norm_num [answerSign]

private def parityWord {n : ℕ} (wires : List (Fin n)) : List (Instr n) :=
  wires.flatMap fun i => [.s i, .s i]

private theorem phase_gate {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.s i).apply ψ x = (if x i then Complex.I else 1) * ψ x := by
  cases h : x i <;> simp [Instr.apply, apply1, sMat, h] <;>
    simpa only [h] using congrArg ψ (Function.update_eq_self i x)

private theorem phase_pair {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer [.s i, .s i] ψ x = answerSign (x i) * ψ x := by
  change (Instr.s i).apply ((Instr.s i).apply ψ) x = _
  rw [phase_gate, phase_gate]
  cases x i <;> simp [answerSign, ← mul_assoc]

private theorem run_parityWord {n : ℕ} (mask : List (Fin n)) (ψ : QState n) (x : Qubits n) :
    runLayer (parityWord mask) ψ x = answerSign (mask.foldr (fun i b => xor (x i) b) false) * ψ x := by
  induction mask generalizing ψ with
  | nil => simp [parityWord, runLayer, answerSign]
  | cons i mask ih =>
    have h : runLayer (parityWord (i :: mask)) ψ = runLayer (parityWord mask) (runLayer [.s i, .s i] ψ) :=
      List.foldl_append
    rw [h, ih, phase_pair, List.foldr_cons, answerSign_xor]
    ring

private theorem parityReport_ofFn {n k : ℕ} (out : Fin k → Fin n) (mask : List (Fin k)) (x : Qubits n) :
    parityReport (mask.map Fin.val) (List.ofFn (fun j => x (out j))) =
      (mask.map out).foldr (fun i b => xor (x i) b) false := by
  induction mask with
  | nil => rfl
  | cons i mask ih =>
    simp only [List.map_cons, parityReport, List.foldr_cons] at ih ⊢
    rw [ih]
    simp [List.getD_eq_getElem?_getD]

/-- Load and execute the actual response, apply the native phase for its
reported parity, and uncompute the response. Repeated wires are counted in order. -/
def RoundStep.nativeParityReflection {n : ℕ} (s : RoundStep n) (msg : Str) (mask : List (Fin s.outW.length)) :
    Layered n := s.nativeResponse msg ++ singletonLayers [parityWord (mask.map s.outW.get)] ++
    inverseNativeCircuit (s.nativeResponse msg)

theorem RoundStep.nativeParityReflection_numInstr_le {n : ℕ} (s : RoundStep n) (msg : Str) (mask : List (Fin s.outW.length)) :
    numInstr (s.nativeParityReflection msg mask) ≤ 8 * (n + numInstr s.circ) + 2 * mask.length := by
  have hApp (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hLen (xs : List (Fin n)) : (parityWord xs).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change ([Instr.s i, Instr.s i] ++ parityWord xs).length = 2 * (xs.length + 1)
      rw [List.length_append, ih]
      simp [Nat.mul_add, Nat.add_comm]
  have hPulse : numInstr (singletonLayers [parityWord (mask.map s.outW.get)]) = 2 * mask.length := by
    rw [singletonLayers_numInstr]
    simp [numInstr, hLen]
  have hInit := s.nativeResponse_numInstr_le msg
  have hInv := inverseNativeCircuit_numInstr_le (s.nativeResponse msg)
  simp only [RoundStep.nativeParityReflection, hApp, hPulse]
  omega

theorem RoundStep.nativeParityReflection_run {n : ℕ} (s : RoundStep n) (msg : Str) (mask : List (Fin s.outW.length))
    (ψ : QState n) : runLayered (s.nativeParityReflection msg mask) ψ = s.responseSign msg (parityReport (mask.map Fin.val)) *ᵥ ψ := by
  let U := s.responseMatrix msg
  let bit (x : Qubits n) := parityReport (mask.map Fin.val) (List.ofFn fun j => x (s.outW.get j))
  let D : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun x => if bit x then 1 else 0
  let Z : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun x => answerSign (bit x)
  have hDiagonal : Z = 1 - (2 : ℝ) • D := by
    ext x y
    by_cases h : x = y
    · subst y
      cases hBit : bit x <;> norm_num [Z, D, hBit, answerSign, Complex.real_smul]
    · simp [Z, D, Matrix.one_apply_ne h, h]
  have hMatrix : Uᴴ * Z * U = s.responseSign msg (parityReport (mask.map Fin.val)) := by
    unfold RoundStep.responseSign RoundStep.responseEffect
    change Uᴴ * Z * U = 1 - (2 : ℝ) • (Uᴴ * D * U)
    rw [hDiagonal, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, s.responseMatrix_unitary]
  have hPulse (φ : QState n) : runLayered (singletonLayers [parityWord (mask.map s.outW.get)]) φ = Z *ᵥ φ := by
    rw [singletonLayers_run]
    funext x
    change runLayer (parityWord (mask.map s.outW.get)) φ x = _
    rw [run_parityWord, Matrix.mulVec_diagonal]
    exact congrArg (fun u => answerSign u * φ x) (parityReport_ofFn s.outW.get mask x).symm
  have hAppend (a b : Layered n) (φ : QState n) : runLayered (a ++ b) φ = runLayered b (runLayered a φ) :=
    List.foldl_append
  rw [RoundStep.nativeParityReflection, hAppend, hAppend, s.nativeResponse_run, hPulse, s.nativeResponse_inverse,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact congrArg (fun M => M *ᵥ ψ) hMatrix

end QSampVerif
