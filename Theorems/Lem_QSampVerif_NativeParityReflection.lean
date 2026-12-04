import Theorems.Lem_QSampVerif_NativeResponse
import Theorems.Lem_QSampVerif_CompiledSwitching

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Read a parity from the indicated positions of an actual response string. -/
def parityReport (mask : List ℕ) (r : Str) : Bool :=
  mask.foldr (fun j b => xor (r.getD j false) b) false

private def parityWord {n : ℕ} (wires : List (Fin n)) : List (Instr n) :=
  wires.flatMap fun i => [.s i, .s i]

theorem nativePhaseGate_run {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.s i).apply ψ x = (if x i then Complex.I else 1) * ψ x := by
  cases h : x i <;> simp [Instr.apply, apply1, sMat, h] <;>
    simpa only [h] using congrArg ψ (Function.update_eq_self i x)

/-- A relative minus sign on an interference branch, using one existing wire. -/
def nativeNegation {n : ℕ} (i : Fin n) : Layered n :=
  [[.x i, .s i, .s i, .x i, .s i, .s i]]

theorem nativeNegation_run {n : ℕ} (i : Fin n) (ψ : QState n) :
    runLayered (nativeNegation i) ψ = -ψ := by
  funext x
  change (Instr.s i).apply ((Instr.s i).apply ((Instr.x i).apply ((Instr.s i).apply
    ((Instr.s i).apply ((Instr.x i).apply ψ))))) x = -ψ x
  rw [nativePhaseGate_run, nativePhaseGate_run, x_apply_update, nativePhaseGate_run, nativePhaseGate_run,
    x_apply_update, Function.update_self, Function.update_idem, Bool.not_not, Function.update_eq_self]
  cases x i <;> simp [← mul_assoc, Complex.I_sq]

private theorem phase_pair {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer [.s i, .s i] ψ x = answerSign (x i) * ψ x := by
  change (Instr.s i).apply ((Instr.s i).apply ψ) x = _
  rw [nativePhaseGate_run, nativePhaseGate_run]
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

/-- Placing the original native response also places its complete
parity reflection when the ordered original report wires are placed. -/
theorem RoundStep.nativeParityReflection_embed_of_response {n m : ℕ} (e : Fin n ↪ Fin m)
    (s : RoundStep n) (t : RoundStep m) (msg : Str) (mask : List (Fin s.outW.length))
    (other : List (Fin t.outW.length))
    (hResponse : t.nativeResponse msg = Steane.embedCircuit e (s.nativeResponse msg))
    (hReport : other.map t.outW.get = (mask.map s.outW.get).map e) :
    t.nativeParityReflection msg other = Steane.embedCircuit e (s.nativeParityReflection msg mask) := by
  have hWord (ws : List (Fin n)) : parityWord (ws.map e) = (parityWord ws).map (Steane.embedInstr e) := by
    induction ws with
    | nil => rfl
    | cons i ws ih =>
      simp only [parityWord,List.map_cons,List.flatMap_cons,List.map_append,List.map_nil,Steane.embedInstr]
      exact congrArg (fun rest => [.s (e i),.s (e i)] ++ rest) ih
  unfold RoundStep.nativeParityReflection
  rw [native_embedCircuit_append,native_embedCircuit_append,hResponse,inverseNativeCircuit_embed,hReport,
    native_embedCircuit_singletonLayers,hWord]
  rfl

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
  let Z : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun x => answerSign (bit x)
  have hMatrix : Uᴴ * Z * U = s.responseSign msg (parityReport (mask.map Fin.val)) := by
    unfold Z answerSign bit U
    exact (s.responseSign_as_diagonal msg (parityReport (mask.map Fin.val))).symm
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
