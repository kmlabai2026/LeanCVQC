import Theorems.Lem_QSampVerif_NativeGateEncoding
import Theorems.Lem_QSampVerif_NativeCircuitAdjoint

set_option autoImplicit false

namespace QSampVerif.NativeControlledGates

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem run_append {n : ℕ} (left right : List (Instr n)) (ψ : QState n) :
    runLayer (left ++ right) ψ = runLayer right (runLayer left ψ) := List.foldl_append ..

private theorem sqrtTwo_inv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem update_same_of {n : ℕ} (x : Qubits n) (q : Fin n) (b : Bool) (hb : x q = b) :
    Function.update x q b = x := by rw [← hb, Function.update_eq_self]

private theorem apply1_comp {n : ℕ} (A B : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 A i (apply1 B i ψ) = apply1 (A * B) i ψ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Hadamards convert a conditional phase on the target bit to a conditional flip. -/
theorem hadamard_conditionalPhase {n : ℕ} (target : Fin n) (enable : Qubits n → Bool)
    (hEnable : ∀ x b, enable (Function.update x target b) = enable x) (ψ : QState n) (x : Qubits n) :
    apply1 hMat target (fun y => if enable y && y target then -apply1 hMat target ψ y else apply1 hMat target ψ y) x =
      ψ (Function.update x target (xor (x target) (enable x))) := by
  cases hE : enable x <;> cases hX : x target
  all_goals
    simp only [apply1, Fintype.sum_bool, hEnable, hE, hX, Function.update_self, Function.update_idem,
      hMat, Matrix.of_apply, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_true, if_false,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Complex.ofReal_inv]
    ring_nf
    norm_num [← Complex.ofReal_inv, sqrtTwo_inv_sq]
    ring

/-- Exact Toffoli, implemented by the native CCZ word between two Hadamards. -/
def toffoli {n : ℕ} (a b target : Fin n) (hab : a ≠ b) (hat : a ≠ target) (hbt : b ≠ target) : List (Instr n) :=
  [.h target] ++ nativeCCZWord a b target hab hat hbt ++ [.h target]

theorem toffoli_length {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (toffoli a b t hab hat hbt).length = 37 := by simp [toffoli, nativeCCZWord_length]

/-- Toffoli acts as the stated permutation on any complex amplitude vector. -/
theorem run_toffoli {n : ℕ} (a b target : Fin n) (hab : a ≠ b) (hat : a ≠ target) (hbt : b ≠ target)
    (ψ : QState n) (x : Qubits n) : runLayer (toffoli a b target hab hat hbt) ψ x =
      ψ (Function.update x target (xor (x target) (x a && x b))) := by
  simp only [toffoli, run_append]
  change apply1 hMat target (runLayer (nativeCCZWord a b target hab hat hbt) (apply1 hMat target ψ)) x = _
  have hCCZ : runLayer (nativeCCZWord a b target hab hat hbt) (apply1 hMat target ψ) =
      fun y => if y a && y b && y target then -apply1 hMat target ψ y else apply1 hMat target ψ y :=
    funext (run_nativeCCZWord a b target hab hat hbt (apply1 hMat target ψ))
  rw [hCCZ]
  exact hadamard_conditionalPhase target (fun y => y a && y b) (by
    intro y bit
    rw [Function.update_of_ne hat, Function.update_of_ne hbt]) ψ x

private theorem apply_x {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.x i).apply ψ x = ψ (Function.update x i (!x i)) := by
  cases hi : x i <;> simp [Instr.apply, apply1, xMat, hi]

/-- Native controlled X needs one CNOT. -/
theorem run_controlledX {n : ℕ} (control target : Fin n) (h : control ≠ target) (ψ : QState n) (x : Qubits n) :
    runLayer [.cnot control target h] ψ x = if x control then (Instr.x target).apply ψ x else ψ x := by
  change ψ (Function.update x target (xor (x target) (x control))) = _
  rw [apply_x]
  cases hc : x control <;> simp

/-- Native controlled CNOT needs one Toffoli. -/
theorem run_controlledCnot {n : ℕ} (control a target : Fin n) (hca : control ≠ a)
    (hct : control ≠ target) (hat : a ≠ target) (ψ : QState n) (x : Qubits n) :
    runLayer (toffoli control a target hca hct hat) ψ x =
      if x control then (Instr.cnot a target hat).apply ψ x else ψ x := by
  rw [run_toffoli]
  cases hc : x control <;> simp [Instr.apply, cnotState]

/-- The clean AND wire selects a phase and is uncomputed by the second Toffoli. -/
def controlledPhase {n : ℕ} (isT : Bool) (control target ancilla : Fin n)
    (hct : control ≠ target) (hca : control ≠ ancilla) (hta : target ≠ ancilla) : List (Instr n) :=
  let compute := toffoli control target ancilla hct hca hta
  compute ++ [if isT then .t ancilla else .s ancilla] ++ compute

private noncomputable def phase (isT : Bool) : ℂ := if isT then Complex.exp (Complex.I * Real.pi / 4) else Complex.I

private theorem apply_phase {n : ℕ} (isT : Bool) (wire : Fin n) (ψ : QState n) (x : Qubits n) :
    (if isT then Instr.t wire else Instr.s wire).apply ψ x = (if x wire then phase isT else 1) * ψ x := by
  cases isT <;> cases hw : x wire <;>
    simp [Instr.apply, apply1, sMat, tMat, phase, hw, update_same_of x wire _ hw]

private theorem run_controlledPhase_diagonal {n : ℕ} (isT : Bool) (control target ancilla : Fin n)
    (hct : control ≠ target) (hca : control ≠ ancilla) (hta : target ≠ ancilla)
    (ψ : QState n) (x : Qubits n) :
    runLayer (controlledPhase isT control target ancilla hct hca hta) ψ x =
      (if xor (x ancilla) (x control && x target) then phase isT else 1) * ψ x := by
  let a := xor (x ancilla) (x control && x target)
  let y := Function.update x ancilla a
  simp only [controlledPhase, run_append, run_toffoli]
  change (if isT then Instr.t ancilla else Instr.s ancilla).apply
    (runLayer (toffoli control target ancilla hct hca hta) ψ) y = _
  rw [apply_phase, run_toffoli]
  have hyAnc : y ancilla = a := Function.update_self ..
  have hyC : y control = x control := Function.update_of_ne hca _ _
  have hyT : y target = x target := Function.update_of_ne hta _ _
  rw [hyAnc, hyC, hyT]
  have hReturn : xor a (x control && x target) = x ancilla := by
    dsimp only [a]
    cases x ancilla <;> cases (x control && x target) <;> rfl
  change (if a then phase isT else 1) * ψ (Function.update (Function.update x ancilla a) ancilla
    (xor a (x control && x target))) = _
  rw [hReturn, Function.update_idem, Function.update_eq_self]

/-- Controlled S/T applies the requested phase precisely on the selected target bit. -/
theorem run_controlledPhase {n : ℕ} (isT : Bool) (control target ancilla : Fin n)
    (hct : control ≠ target) (hca : control ≠ ancilla) (hta : target ≠ ancilla)
    (ψ : QState n) (x : Qubits n) (hClean : x ancilla = false) :
    runLayer (controlledPhase isT control target ancilla hct hca hta) ψ x =
      if x control then (if isT then Instr.t target else Instr.s target).apply ψ x else ψ x := by
  rw [run_controlledPhase_diagonal, hClean, Bool.false_xor, apply_phase]
  cases hc : x control <;> simp

theorem controlledPhase_length {n : ℕ} (isT : Bool) (c t a : Fin n)
    (hct : c ≠ t) (hca : c ≠ a) (hta : t ≠ a) :
    (controlledPhase isT c t a hct hca hta).length = 75 := by
  simp [controlledPhase, toffoli_length]

private theorem apply_h_twice {n : ℕ} (i : Fin n) (ψ : QState n) :
    apply1 hMat i (apply1 hMat i ψ) = ψ := by
  have he : hMat = hadamard := by
    ext a b
    cases a <;> cases b <;> simp [hMat, hadamard, Complex.ofReal_inv]
  rw [apply1_comp, he, hadamard_mul_self]
  funext x
  simp [apply1, Matrix.one_apply]

private def controlledZ {n : ℕ} (c t : Fin n) (hct : c ≠ t) : List (Instr n) :=
  [.h t, .cnot c t hct, .h t]

private theorem run_controlledZ {n : ℕ} (c t : Fin n) (hct : c ≠ t) (ψ : QState n) (x : Qubits n) :
    runLayer (controlledZ c t hct) ψ x = if x c && x t then -ψ x else ψ x := by
  let z : QState n := fun y => if y c && y t then -ψ y else ψ y
  have hX : (Instr.cnot c t hct).apply (apply1 hMat t ψ) = apply1 hMat t z := by
    funext y
    have h := hadamard_conditionalPhase t (fun q => q c) (fun q b => Function.update_of_ne hct b q)
      (apply1 hMat t ψ) y
    rw [apply_h_twice] at h
    exact h.symm
  change apply1 hMat t ((Instr.cnot c t hct).apply (apply1 hMat t ψ)) x = _
  rw [hX, apply_h_twice]

private noncomputable def scale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private noncomputable def root : ℂ := Complex.exp (Complex.I * Real.pi / 4)

private theorem root_eq : root = scale + Complex.I * scale := by
  unfold root scale
  rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs]
  ring

private noncomputable def turnMat : Matrix Bool Bool ℂ := sMat * (hMat * (tMat * hMat))

private noncomputable def turnEntry (a b : Bool) : ℂ :=
  (if a then Complex.I else 1) * ((1 + (if a = b then root else -root)) / 2)

private theorem turnMat_apply (a b : Bool) : turnMat a b = turnEntry a b := by
  cases a <;> cases b <;>
    simp [turnMat, turnEntry, Matrix.mul_apply, sMat, tMat, hMat, root] <;>
    ring_nf <;> norm_num [← Complex.ofReal_inv, sqrtTwo_inv_sq] <;> ring

/-- The native change of basis intertwines Pauli Z and Hadamard exactly. -/
private theorem turn_intertwines : turnMat * pauliZ = hMat * turnMat := by
  have hCast : (↑(Real.sqrt 2) : ℂ)⁻¹ = scale := by simp [scale]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, pauliZ, hMat, turnMat_apply, turnEntry, root_eq, hCast] <;>
    ring_nf
  all_goals
    have h₂ : scale ^ 2 = 1 / 2 := sqrtTwo_inv_sq
    have hi : Complex.I ^ 3 = -Complex.I := by rw [pow_succ', Complex.I_sq]; ring
    norm_num [h₂, Complex.I_sq, hi]
    ring

private def turnWord {n : ℕ} (target : Fin n) : List (Instr n) := [.h target, .t target, .h target, .s target]

private theorem run_turn {n : ℕ} (t : Fin n) (ψ : QState n) : runLayer (turnWord t) ψ = apply1 turnMat t ψ := by
  simp [turnWord, runLayer, Instr.apply, apply1_comp, turnMat]

private def inverseWord {n : ℕ} (word : List (Instr n)) := word.reverse.flatMap inverseInstruction

private theorem run_inverseWord_left {n : ℕ} (word : List (Instr n)) (ψ : QState n) :
    runLayer (inverseWord word) (runLayer word ψ) = ψ := by
  have h := inverseNativeCircuit_run [word] ψ
  rw [inverseNativeCircuit, singletonLayers_run] at h
  simpa [inverseWord, runLayered] using h

private theorem run_inverseWord_right {n : ℕ} (word : List (Instr n)) (ψ : QState n) :
    runLayer word (runLayer (inverseWord word) ψ) = ψ := by
  have hInj : Function.Injective (runLayer (inverseWord word)) := by
    intro v w hvw
    have h := congrArg (runLayer (inverseWord (inverseWord word))) hvw
    rwa [run_inverseWord_left, run_inverseWord_left] at h
  apply hInj
  rw [run_inverseWord_left]

/-- Controlled H in the published gate set. The basis change is unconditional on
both branches and uses only H, T, and S on the target. -/
def controlledH {n : ℕ} (control target : Fin n) (hct : control ≠ target) : List (Instr n) :=
  inverseWord (turnWord target) ++ controlledZ control target hct ++ turnWord target

private theorem turn_controlledZ {n : ℕ} (c t : Fin n) (hct : c ≠ t) (ψ : QState n) (x : Qubits n) :
    apply1 turnMat t (runLayer (controlledZ c t hct) ψ) x =
      if x c then apply1 turnMat t (apply1 pauliZ t ψ) x else apply1 turnMat t ψ x := by
  cases hc : x c <;>
    simp [apply1, run_controlledZ, pauliZ, hc, Function.update_of_ne hct, Function.update_self]

theorem run_controlledH {n : ℕ} (control target : Fin n) (hct : control ≠ target) (ψ : QState n) (x : Qubits n) :
    runLayer (controlledH control target hct) ψ x = if x control then (Instr.h target).apply ψ x else ψ x := by
  let ξ := runLayer (inverseWord (turnWord target)) ψ
  have hReturn : apply1 turnMat target ξ = ψ := by
    rw [← run_turn]
    exact run_inverseWord_right _ _
  have hControlled := turn_controlledZ control target hct ξ x
  rw [apply1_comp turnMat, turn_intertwines, ← apply1_comp hMat, hReturn] at hControlled
  simpa [controlledH, run_append, run_turn, Instr.apply, ξ, hReturn] using hControlled

/-- Compile a controlled native instruction with a single reusable clean ancillary wire. -/
def controlledInstr {n : ℕ} (flag ancilla : Fin n) (g : Instr n)
    (hFlag : flag ∉ g.support) (hAnc : ancilla ∉ g.support) (hFA : flag ≠ ancilla) : List (Instr n) := by
  cases g with
  | h i => exact controlledH flag i (by simpa [Instr.support] using hFlag)
  | s i =>
    exact controlledPhase false flag i ancilla (by simpa [Instr.support] using hFlag) hFA
      (Ne.symm (by simpa [Instr.support] using hAnc))
  | t i =>
    exact controlledPhase true flag i ancilla (by simpa [Instr.support] using hFlag) hFA
      (Ne.symm (by simpa [Instr.support] using hAnc))
  | x i => exact [.cnot flag i (by simpa [Instr.support] using hFlag)]
  | cnot i j hij =>
    have h : flag ≠ i ∧ flag ≠ j := by simpa [Instr.support] using hFlag
    exact toffoli flag i j h.1 h.2 hij

/-- Each controlled native instruction is a fixed word under ordered wire
relocation, including its clean ancillary wire and its phase gates. -/
theorem controlledInstr_embed {n m : ℕ} (e : Fin n ↪ Fin m) (flag ancilla : Fin n) (g : Instr n)
    (hf : flag ∉ g.support) (ha : ancilla ∉ g.support) (hfa : flag ≠ ancilla)
    (hf' : e flag ∉ (Steane.embedInstr e g).support) (ha' : e ancilla ∉ (Steane.embedInstr e g).support)
    (hfa' : e flag ≠ e ancilla) :
    controlledInstr (e flag) (e ancilla) (Steane.embedInstr e g) hf' ha' hfa' =
      (controlledInstr flag ancilla g hf ha hfa).map (Steane.embedInstr e) := by
  cases g <;> rfl

/-- The controlled native instruction is exact on the initialized ancillary slice. -/
theorem run_controlledInstr {n : ℕ} (flag ancilla : Fin n) (g : Instr n)
    (hFlag : flag ∉ g.support) (hAnc : ancilla ∉ g.support) (hFA : flag ≠ ancilla)
    (ψ : QState n) (x : Qubits n) (hZero : x ancilla = false) :
    runLayer (controlledInstr flag ancilla g hFlag hAnc hFA) ψ x = if x flag then g.apply ψ x else ψ x := by
  cases g with
  | h i => exact run_controlledH flag i _ ψ x
  | s i => exact run_controlledPhase false flag i ancilla _ _ _ ψ x hZero
  | t i => exact run_controlledPhase true flag i ancilla _ _ _ ψ x hZero
  | x i => exact run_controlledX flag i _ ψ x
  | cnot i j hij => exact run_controlledCnot flag i j _ _ _ ψ x

/-- Every controlled native instruction is a fixed bounded-size gate template. -/
theorem controlledInstr_length {n : ℕ} (flag ancilla : Fin n) (g : Instr n)
    (hFlag : flag ∉ g.support) (hAnc : ancilla ∉ g.support) (hFA : flag ≠ ancilla) :
    (controlledInstr flag ancilla g hFlag hAnc hFA).length ≤ 75 := by
  cases g <;> simp [controlledInstr, controlledPhase_length, toffoli_length, controlledH, inverseWord,
    turnWord, controlledZ, inverseInstruction]

/-- A native gate reads only the amplitude fiber on its support. -/
theorem gate_preserves_fiber {n : ℕ} (g : Instr n) (ψ ξ : QState n) (x : Qubits n)
    (h : ∀ y : Qubits n, (∀ j, j ∉ g.support → y j = x j) → ψ y = ξ y) :
    g.apply ψ x = g.apply ξ x := by
  have hSingle (M : Matrix Bool Bool ℂ) (i : Fin n)
      (hs : ∀ y : Qubits n, (∀ j, j ≠ i → y j = x j) → ψ y = ξ y) :
      apply1 M i ψ x = apply1 M i ξ x := by
    unfold apply1
    apply Finset.sum_congr rfl
    intro b _
    rw [hs (Function.update x i b) (fun j hj => Function.update_of_ne hj b x)]
  cases g with
  | h i => exact hSingle _ i (by simpa [Instr.support] using h)
  | s i => exact hSingle _ i (by simpa [Instr.support] using h)
  | t i => exact hSingle _ i (by simpa [Instr.support] using h)
  | x i => exact hSingle _ i (by simpa [Instr.support] using h)
  | cnot i j hij =>
    apply h
    intro k hk
    have hn : k ≠ j := (show k ≠ i ∧ k ≠ j by simpa [Instr.support] using hk).2
    exact Function.update_of_ne hn _ _

/-- The controlled instruction restores its zero ancilla on a state supported there. -/
theorem controlledInstr_clean {n : ℕ} (flag ancilla : Fin n) (g : Instr n)
    (hFlag : flag ∉ g.support) (hAnc : ancilla ∉ g.support) (hFA : flag ≠ ancilla)
    (ψ : QState n) (hψ : ∀ x : Qubits n, x ancilla = true → ψ x = 0)
    (x : Qubits n) (hX : x ancilla = true) :
    runLayer (controlledInstr flag ancilla g hFlag hAnc hFA) ψ x = 0 := by
  have hPure : g.apply ψ x = 0 := by
    have h := gate_preserves_fiber g ψ (fun _ => 0) x (fun y hy => hψ y ((hy ancilla hAnc).trans hX))
    rw [h]
    cases g <;> simp [Instr.apply, apply1, cnotState]
  have hx := hψ x hX
  cases g with
  | h i =>
    change runLayer (controlledH flag i _) ψ x = 0
    rw [run_controlledH, hPure, hx, ite_self]
  | s i =>
    change runLayer (controlledPhase false flag i ancilla _ _ _) ψ x = 0
    rw [run_controlledPhase_diagonal, hx, mul_zero]
  | t i =>
    change runLayer (controlledPhase true flag i ancilla _ _ _) ψ x = 0
    rw [run_controlledPhase_diagonal, hx, mul_zero]
  | x i =>
    change runLayer [.cnot flag i _] ψ x = 0
    rw [run_controlledX, hPure, hx, ite_self]
  | cnot i j hij =>
    change runLayer (toffoli flag i j _ _ _) ψ x = 0
    rw [run_controlledCnot, hPure, hx, ite_self]

/-- A native instruction and the program bit that enables it. -/
structure GuardedInstruction (n : ℕ) (ancilla : Fin n) where
  flag : Fin n
  gate : Instr n
  flagFree : flag ∉ gate.support
  ancillaFree : ancilla ∉ gate.support
  distinct : flag ≠ ancilla

/-- A fixed word of guarded instructions. The circuit is independent of the flag values. -/
def guardedWord {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla)) : List (Instr n) :=
  program.flatMap fun step => controlledInstr step.flag ancilla step.gate step.flagFree step.ancillaFree step.distinct

/-- The native instructions selected by a computational-basis assignment to the program wires. -/
def selectedWord {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla))
    (x : Qubits n) : List (Instr n) :=
  program.filterMap fun step => if x step.flag then some step.gate else none

/-- A fixed guarded circuit executes exactly the selected instructions, in order.
All program bits are spectator wires for the underlying native instructions. -/
theorem run_guardedWord {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla))
    (hFlags : ∀ a ∈ program, ∀ b ∈ program, a.flag ∉ b.gate.support)
    (ψ : QState n) (x : Qubits n) (hZero : x ancilla = false) :
    runLayer (guardedWord program) ψ x = runLayer (selectedWord program x) ψ x := by
  induction program using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton word step ih =>
    have hPrefix : ∀ a ∈ word, ∀ b ∈ word, a.flag ∉ b.gate.support := by
      intro a ha b hb
      exact hFlags a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)
    simp only [guardedWord, List.flatMap_append, List.flatMap_singleton, run_append, run_controlledInstr _ _ _ _ _ _ _ _ hZero]
    have hUnpack : selectedWord (word ++ [step]) x =
        selectedWord word x ++ (if x step.flag then [step.gate] else []) := by
      cases h : x step.flag <;> simp [selectedWord, h]
    rw [hUnpack, run_append]
    by_cases hStep : x step.flag = true
    · simp only [hStep, ↓reduceIte]
      change step.gate.apply (runLayer (guardedWord word) ψ) x =
        step.gate.apply (runLayer (selectedWord word x) ψ) x
      apply gate_preserves_fiber
      intro y hy
      have hY : y ancilla = false := (hy ancilla step.ancillaFree).trans hZero
      rw [ih hPrefix y hY]
      have hs : selectedWord word y = selectedWord word x := by
        apply List.filterMap_congr
        intro a ha
        rw [hy a.flag (hFlags a (List.mem_append_left _ ha) step (by simp))]
      rw [hs]
    · simp only [hStep]
      exact ih hPrefix x hZero

/-- The scratch wire remains zero throughout the composed guarded-word interface. -/
theorem guardedWord_clean {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla))
    (ψ : QState n) (hψ : ∀ x : Qubits n, x ancilla = true → ψ x = 0)
    (x : Qubits n) (hX : x ancilla = true) : runLayer (guardedWord program) ψ x = 0 := by
  induction program generalizing ψ with
  | nil => exact hψ x hX
  | cons g gs ih =>
    simp only [guardedWord, List.flatMap_cons, run_append]
    exact ih _ (controlledInstr_clean g.flag ancilla g.gate g.flagFree g.ancillaFree g.distinct ψ hψ)

theorem guardedWord_length {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla)) :
    (guardedWord program).length ≤ 75 * program.length := by
  induction program with
  | nil => simp [guardedWord]
  | cons g gs ih =>
    have h := controlledInstr_length g.flag ancilla g.gate g.flagFree g.ancillaFree g.distinct
    simp only [guardedWord, List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add,
      Nat.mul_one] at *
    omega

end QSampVerif.NativeControlledGates
