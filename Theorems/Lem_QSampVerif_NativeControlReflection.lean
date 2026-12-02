import Definitions.QSampVerif_SteaneEncoder
import Theorems.Lem_QSampVerif_NativeResponse
import Theorems.Lem_QSampVerif_CHSHInterference

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private def afterControl (n : ℕ) : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩

def controlCons {n : ℕ} (b : Bool) (x : Qubits n) : Qubits (n + 1) :=
  Fin.cons (α := fun _ => Bool) b x

@[simp] private theorem controlCons_zero {n : ℕ} (b : Bool) (x : Qubits n) : controlCons b x 0 = b :=
  Fin.cons_zero (α := fun _ => Bool) b x

@[simp] private theorem controlCons_succ {n : ℕ} (b : Bool) (x : Qubits n) (i : Fin n) :
    controlCons b x i.succ = x i := Fin.cons_succ (α := fun _ => Bool) b x i

private theorem replaceAfterControl {n : ℕ} (b : Bool) (x y : Qubits n) :
    Steane.replaceBits (afterControl n) (controlCons b x) y = controlCons b y := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Steane.replaceBits_outside (afterControl n) _ _ _]
    · simp
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
  · exact Steane.replaceBits_inside (afterControl n) _ _ i

private theorem embedAfterControl_fiber {n : ℕ} (c : Layered n) (ψ : QState (n + 1)) (b : Bool) :
    (fun x => runLayered (Steane.embedCircuit (afterControl n) c) ψ (controlCons b x)) =
      runLayered c (fun x => ψ (controlCons b x)) := by
  let x₀ : Qubits n := fun _ => false
  have h := Steane.runEmbedded_fiber (afterControl n) c (controlCons b x₀) ψ
  simpa only [replaceAfterControl] using h

private theorem updateAfterControl {n : ℕ} (b d : Bool) (x : Qubits n) (i : Fin n) :
    Function.update (controlCons b x) i.succ d = controlCons b (Function.update x i d) :=
  (Fin.cons_update (α := fun _ => Bool) b _ _ _).symm

private def controlPhase {n : ℕ} (i : Fin n) : Layered (n + 1) :=
  [[.h i.succ], [.cnot 0 i.succ (Fin.succ_ne_zero i).symm], [.h i.succ]]

private theorem controlPhase_run {n : ℕ} (i : Fin n) (ψ : QState (n + 1))
    (b : Bool) (x : Qubits n) :
    runLayered (controlPhase i) ψ (controlCons b x) =
      (if b && x i then (-1 : ℂ) else 1) * ψ (controlCons b x) := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsqrt
    rw [inv_pow, h, one_div]
  cases b <;> cases hx : x i
  all_goals
    have hkeep : Function.update x i (x i) = x := Function.update_eq_self _ _
    rw [hx] at hkeep
    simp only [controlPhase, runLayered, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply,
      apply1, cnotState, Fintype.sum_bool, updateAfterControl, controlCons_succ, controlCons_zero,
      Function.update_self, Function.update_idem, hMat, Matrix.of_apply, Complex.ofReal_inv, hx,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.xor_true, Bool.xor_false,
      Bool.not_false, Bool.not_true, if_false, if_true, one_mul, hkeep]
    ring_nf
    simp only [hs]
    ring

/-- Perform the response unitary, apply one controlled phase to a report wire, and
uncompute the response. The native gates of the prover itself act unconditionally. -/
def RoundStep.nativeControlledReflection {n : ℕ} (s : RoundStep n) (m : Str) (wire : Fin n) :
    Layered (n + 1) :=
  Steane.embedCircuit (afterControl n) (s.nativeResponse m) ++ controlPhase wire ++
    Steane.embedCircuit (afterControl n) (inverseNativeCircuit (s.nativeResponse m))

/-- Reflection obtained by writing a minus sign on the selected physical response wire. -/
noncomputable def RoundStep.nativeWireReflection {n : ℕ} (s : RoundStep n) (m : Str) (wire : Fin n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  (s.responseMatrix m)ᴴ *
    Matrix.diagonal (fun x : Qubits n => if x wire then (-1 : ℂ) else 1) * s.responseMatrix m

theorem RoundStep.nativeControlledReflection_run {n : ℕ} (s : RoundStep n) (m : Str) (wire : Fin n)
    (ψ : QState (n + 1)) (b : Bool) (x : Qubits n) :
    runLayered (s.nativeControlledReflection m wire) ψ (controlCons b x) =
      if b then (s.nativeWireReflection m wire *ᵥ fun y => ψ (controlCons b y)) x else ψ (controlCons b x) := by
  let U := s.responseMatrix m
  let v : QState n := fun y => ψ (controlCons b y)
  let before := Steane.embedCircuit (afterControl n) (s.nativeResponse m)
  let middle := runLayered (controlPhase wire) (runLayered before ψ)
  have hRun (a c : Layered (n + 1)) (φ : QState (n + 1)) :
      runLayered (a ++ c) φ = runLayered c (runLayered a φ) := List.foldl_append
  have hBefore : (fun y => runLayered before ψ (controlCons b y)) = U *ᵥ v := by
    rw [embedAfterControl_fiber, s.nativeResponse_run]
  have hMiddle : (fun y => middle (controlCons b y)) =
      Matrix.diagonal (fun y : Qubits n => if b && y wire then (-1 : ℂ) else 1) *ᵥ (U *ᵥ v) := by
    funext y
    dsimp only [middle]
    rw [controlPhase_run, Matrix.mulVec_diagonal]
    exact congrArg (fun φ : QState n => _ * φ y) hBefore
  have hFinish := congrFun (embedAfterControl_fiber (inverseNativeCircuit (s.nativeResponse m)) middle b) x
  rw [RoundStep.nativeControlledReflection, hRun, hRun]
  change _ = if b then (s.nativeWireReflection m wire *ᵥ v) x else v x
  rw [hFinish, hMiddle, s.nativeResponse_inverse]
  cases b
  · simp only [Bool.false_and, Bool.false_eq_true, if_false, Matrix.diagonal_one,
      Matrix.one_mul, Matrix.mulVec_mulVec, U, s.responseMatrix_unitary, Matrix.one_mulVec]
  · simp only [Bool.true_and, if_true, Matrix.mulVec_mulVec, RoundStep.nativeWireReflection, U,
      Matrix.mul_assoc]

theorem RoundStep.nativeWireReflection_eq_head {n : ℕ} (s : RoundStep n) (m : Str)
    (wire : Fin n) (hWire : s.outW.head? = some wire) :
    s.nativeWireReflection m wire = s.responseSign m (fun r => r.getD 0 false) := by
  let U := s.responseMatrix m
  let D : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun x => if x wire then 1 else 0
  have hRead (x : Qubits n) : (List.ofFn (fun j : Fin s.outW.length => x (s.outW.get j))).getD 0 false =
      x wire := by
    cases s with
    | mk inW circ outW =>
      cases outW with
      | nil => simp at hWire
      | cons w ws =>
        have hw : w = wire := by simpa using hWire
        subst w
        simp [List.getD_eq_getElem?_getD]
  have hSign : (Matrix.diagonal fun x : Qubits n => if x wire then (-1 : ℂ) else 1) = 1 - (2 : ℝ) • D := by
    ext x y
    by_cases h : x = y
    · subst y
      cases hx : x wire <;> norm_num [D, hx, Complex.real_smul]
    · simp [D, h, Matrix.one_apply_ne h]
  unfold RoundStep.nativeWireReflection RoundStep.responseSign RoundStep.responseEffect
  simp only [hRead]
  change Uᴴ * (Matrix.diagonal fun x : Qubits n => if x wire then (-1 : ℂ) else 1) * U = 1 - (2 : ℝ) • (Uᴴ * D * U)
  rw [hSign, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, s.responseMatrix_unitary]

private theorem controlHadamard_run {n : ℕ} (ψ : QState (n + 1)) (b : Bool) (x : Qubits n) :
    runLayered [[.h 0]] ψ (controlCons b x) = ∑ c : Bool, hadamard b c * ψ (controlCons c x) := by
  have hUpdate (c : Bool) : Function.update (controlCons b x) 0 c = controlCons c x := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp
  simp only [runLayered, List.foldl_cons, List.foldl_nil, runLayer, Instr.apply, apply1,
    controlCons_zero, hUpdate]
  congr 1
  funext c
  cases b <;> cases c <;> simp [hMat, hadamard, Complex.ofReal_inv]

/-- Perform the two controlled response reflections in sequence and read the added
wire in the Hadamard basis. The phase checks share the same physical report wire. -/
def RoundStep.nativeCHSHInterference {n : ℕ} (s : RoundStep n) (msgF msgG : Str) (wire : Fin n) :
    Layered (n + 1) :=
  singletonLayers ([[.h 0]] ++ s.nativeControlledReflection msgF wire ++ s.nativeControlledReflection msgG wire ++ [[.h 0]])

set_option maxHeartbeats 550000 in
/-- The zero-readout branch of the actual native circuit has the exact accepting
Kraus amplitude from the controlled-reflection Hadamard test. -/
theorem RoundStep.nativeCHSHInterference_run {n : ℕ} (s : RoundStep n) (msgF msgG : Str)
    (wire : Fin n) (ψ : QState n) (x : Qubits n) :
    let F := s.nativeWireReflection msgF wire
    let G := s.nativeWireReflection msgG wire
    let input : QState (n + 1) := fun y => if y 0 then 0 else ψ (Fin.tail y)
    runLayered (s.nativeCHSHInterference msgF msgG wire) input (controlCons false x) =
      (((1 / 2 : ℝ) • ((1 : Matrix (Qubits n) (Qubits n) ℂ) + G * F)) *ᵥ ψ) x := by
  let F := s.nativeWireReflection msgF wire
  let G := s.nativeWireReflection msgG wire
  let input : QState (n + 1) := fun y => if y 0 then 0 else ψ (Fin.tail y)
  let H : Layered (n + 1) := [[.h 0]]
  let v₁ := runLayered H input
  let v₂ := runLayered (s.nativeControlledReflection msgF wire) v₁
  let v₃ := runLayered (s.nativeControlledReflection msgG wire) v₂
  have hAppend (u v : Layered (n + 1)) (φ : QState (n + 1)) :
      runLayered (u ++ v) φ = runLayered v (runLayered u φ) := List.foldl_append
  have hFirst (b : Bool) : (fun y => v₁ (controlCons b y)) = (Real.sqrt 2 : ℂ)⁻¹ • ψ := by
    funext y
    change runLayered [[.h 0]] input (controlCons b y) = _
    rw [controlHadamard_run]
    cases b <;> simp [input, controlCons, hadamard]
  have hSecond (b : Bool) : (fun y => v₂ (controlCons b y)) =
      (Real.sqrt 2 : ℂ)⁻¹ • (if b then F *ᵥ ψ else ψ) := by
    funext y
    change runLayered (s.nativeControlledReflection msgF wire) v₁ (controlCons b y) = _
    rw [s.nativeControlledReflection_run, hFirst b]
    cases b
    · simpa only [Bool.false_eq_true, if_false] using congrFun (hFirst false) y
    · simp only [F, if_true, Matrix.mulVec_smul]
  have hThird (b : Bool) : (fun y => v₃ (controlCons b y)) =
      (Real.sqrt 2 : ℂ)⁻¹ • (if b then (G * F) *ᵥ ψ else ψ) := by
    funext y
    change runLayered (s.nativeControlledReflection msgG wire) v₂ (controlCons b y) = _
    rw [s.nativeControlledReflection_run, hSecond b]
    cases b
    · simpa only [Bool.false_eq_true, if_false] using congrFun (hSecond false) y
    · simp only [G, if_true, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    rw [inv_pow, h, one_div]
  simp only [RoundStep.nativeCHSHInterference, singletonLayers_run, hAppend]
  change runLayered [[.h 0]] v₃ (controlCons false x) = _
  rw [controlHadamard_run, Fintype.sum_bool, congrFun (hThird false) x, congrFun (hThird true) x]
  simp only [hadamard, Matrix.of_apply, Bool.false_and, Bool.false_eq_true, if_false, if_true,
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, ← hs]
  ring

/-- A single native circuit realizes the test effect on the outcome-forgotten
response state. The physical readout is zero on the added control wire. -/
theorem RoundStep.nativeCHSHInterference_weight {n : ℕ} (s : RoundStep n) (msgF msgG : Str)
    (wire : Fin n) (hWire : s.outW.head? = some wire) (ψ : QState n) :
    let F := s.responseSign msgF (fun r => r.getD 0 false)
    let G := s.responseSign msgG (fun r => r.getD 0 false)
    let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
    let input : QState (n + 1) := fun y => if y 0 then 0 else ψ (Fin.tail y)
    bornWeight (fun x => runLayered (s.nativeCHSHInterference msgF msgG wire) input (controlCons false x)) =
      chshExpect E (Matrix.vecMulVec ψ (star ψ)) := by
  let F := s.responseSign msgF (fun r => r.getD 0 false)
  let G := s.responseSign msgG (fun r => r.getD 0 false)
  let K := (1 / 2 : ℝ) • ((1 : Matrix (Qubits n) (Qubits n) ℂ) + G * F)
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hBranch (x : Qubits n) :
      runLayered (s.nativeCHSHInterference msgF msgG wire)
        (fun y => if y 0 then 0 else ψ (Fin.tail y)) (controlCons false x) = (K *ᵥ ψ) x := by
    simpa only [RoundStep.nativeWireReflection_eq_head _ _ _ hWire, K, F, G] using
      s.nativeCHSHInterference_run msgF msgG wire ψ x
  have hE := compiledCHSH_interference_effect F G (s.responseSign_hermitian _ _) (s.responseSign_hermitian _ _)
    (s.responseSign_square _ _) (s.responseSign_square _ _)
  simp only [hBranch, bornWeight]
  rw [← refMass_ket, refMass, Matrix.trace_mul_comm (K * ρ), ← Matrix.mul_assoc]
  change ((Kᴴ * K) * ρ).trace.re = _
  rw [hE]
  rfl

private theorem numInstr_append {n : ℕ} (c d : Layered n) : numInstr (c ++ d) = numInstr c + numInstr d := by
  simp [numInstr]

private theorem numInstr_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    numInstr (Steane.embedCircuit e c) = numInstr c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change (l.map (Steane.embedInstr e)).length + numInstr (Steane.embedCircuit e c) = l.length + numInstr c
    rw [List.length_map, ih]

theorem RoundStep.nativeCHSHInterference_layerOk {n : ℕ} (s : RoundStep n) (msgF msgG : Str) (wire : Fin n) :
    ∀ l ∈ s.nativeCHSHInterference msgF msgG wire, LayerOk l := singletonLayers_layerOk _

theorem RoundStep.nativeCHSHInterference_numInstr_le {n : ℕ} (s : RoundStep n) (msgF msgG : Str) (wire : Fin n) :
    numInstr (s.nativeCHSHInterference msgF msgG wire) ≤ 16 * (n + numInstr s.circ) + 8 := by
  simp only [RoundStep.nativeCHSHInterference, singletonLayers_numInstr, RoundStep.nativeControlledReflection,
    numInstr_append, numInstr_embed]
  have hH : numInstr ([[(Instr.h 0 : Instr (n + 1))]]) = 1 := rfl
  have hCZ : numInstr (controlPhase wire) = 3 := rfl
  rw [hH, hCZ]
  have hF := s.nativeResponse_numInstr_le msgF
  have hG := s.nativeResponse_numInstr_le msgG
  have hFi := inverseNativeCircuit_numInstr_le (s.nativeResponse msgF)
  have hGi := inverseNativeCircuit_numInstr_le (s.nativeResponse msgG)
  omega

end QSampVerif
