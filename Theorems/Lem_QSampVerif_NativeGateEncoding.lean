import Theorems.Lem_QSampVerif_RealExactGadgets
import Theorems.Lem_QSampVerif_ProverNormalization
import Definitions.QSampVerif_SteaneEncoder

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private noncomputable def eighthPhase : ℂ := Complex.exp (Complex.I * Real.pi / 4)

private theorem eighthPhase_pow_four : eighthPhase ^ 4 = -1 := by
  rw [eighthPhase, ← Complex.exp_nat_mul]
  rw [show (↑(4 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

private theorem eighthPhase_pow_sixteen : eighthPhase ^ 16 = 1 := by
  rw [show (16 : ℕ) = 4 * 4 by decide, pow_mul, eighthPhase_pow_four]
  norm_num

private theorem runLayer_append_native {n : ℕ} (xs ys : List (Instr n)) (ψ : QState n) :
    runLayer (xs ++ ys) ψ = runLayer ys (runLayer xs ψ) := List.foldl_append ..

private theorem phaseGate_apply {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.t i).apply ψ x = (if x i then eighthPhase else 1) * ψ x := by
  change apply1 tMat i ψ x = _
  unfold apply1
  rw [Finset.sum_eq_single (x i)]
  · simp [tMat, eighthPhase, Function.update_eq_self]
  · intro k _ hk
    simp [tMat, Ne.symm hk]
  · simp

private theorem run_phaseGatePow {n : ℕ} (i : Fin n) (k : ℕ) (ψ : QState n) (x : Qubits n) :
    runLayer (List.replicate k (Instr.t i)) ψ x = (if x i then eighthPhase ^ k else 1) * ψ x := by
  induction k generalizing ψ with
  | zero => simp [runLayer]
  | succ k ih =>
    rw [List.replicate_succ]
    change runLayer (List.replicate k (Instr.t i)) ((Instr.t i).apply ψ) x = _
    rw [ih, phaseGate_apply]
    cases x i <;> simp [pow_succ, mul_assoc]

theorem runFourPhaseGates {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer (List.replicate 4 (Instr.t i)) ψ x = (if x i then -1 else 1) * ψ x := by
  rw [run_phaseGatePow,eighthPhase_pow_four]

private def parityPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : ℕ) : List (Instr n) :=
  [.cnot i j hij] ++ List.replicate k (.t j) ++ [.cnot i j hij]

private theorem run_parityPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : ℕ)
    (ψ : QState n) (x : Qubits n) :
    runLayer (parityPair i j hij k) ψ x = (if xor (x j) (x i) then eighthPhase ^ k else 1) * ψ x := by
  rw [parityPair, runLayer_append_native, runLayer_append_native]
  change runLayer (List.replicate k (.t j)) ((Instr.cnot i j hij).apply ψ)
    (Function.update x j (xor (x j) (x i))) = _
  rw [run_phaseGatePow]
  simp only [Instr.apply, cnotState, Function.update_self, Function.update_of_ne hij, Function.update_idem]
  cases x i <;> cases hJ : x j <;>
    simp [hJ, show ∀ b : Bool, x j = b → Function.update x j b = x from fun b hb => by
      rw [← hb, Function.update_eq_self]]

private def parityTriple {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k) : List (Instr n) :=
  [.cnot i k hik, .cnot j k hjk, .t k, .cnot j k hjk, .cnot i k hik]

private theorem run_parityTriple {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : QState n) (x : Qubits n) :
    runLayer (parityTriple i j k hik hjk) ψ x =
      (if xor (xor (x k) (x i)) (x j) then eighthPhase else 1) * ψ x := by
  let f (a : Fin n) (s : Qubits n) := Function.update s k (xor (s k) (s a))
  change (Instr.t k).apply ((Instr.cnot j k hjk).apply ((Instr.cnot i k hik).apply ψ))
    (f j (f i x)) = _
  rw [phaseGate_apply]
  change (if f j (f i x) k then eighthPhase else 1) * ψ (f i (f j (f j (f i x)))) = _
  simp only [f, Function.update_self, Function.update_of_ne hik, Function.update_of_ne hjk,
    Function.update_idem]
  cases x i <;> cases x j <;> cases hK : x k <;>
    simp [hK, show ∀ b : Bool, x k = b → Function.update x k b = x from fun b hb => by
      rw [← hb, Function.update_eq_self]]

/-- Clifford+T translation of CCZ using the three single bits, their three pair
parities with inverse T phases, and the triple parity. Every parity is uncomputed. -/
def nativeCCZWord {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : List (Instr n) :=
  [.t i, .t j, .t k] ++ parityPair i j hij 7 ++ parityPair i k hik 7 ++
    parityPair j k hjk 7 ++ parityTriple i j k hik hjk

theorem nativeCCZWord_length {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (nativeCCZWord i j k hij hik hjk).length = 35 := rfl

private theorem run_three_phaseGates {n : ℕ} (i j k : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer [.t i, .t j, .t k] ψ x =
      (if x k then eighthPhase else 1) * ((if x j then eighthPhase else 1) *
        ((if x i then eighthPhase else 1) * ψ x)) := by
  change (Instr.t k).apply ((Instr.t j).apply ((Instr.t i).apply ψ)) x = _
  rw [phaseGate_apply, phaseGate_apply, phaseGate_apply]

/-- Exact action of the translated CCZ on arbitrary complex amplitudes, including
inputs entangled with other wires of the circuit. -/
theorem run_nativeCCZWord {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : QState n) (x : Qubits n) :
    runLayer (nativeCCZWord i j k hij hik hjk) ψ x = if x i && x j && x k then -ψ x else ψ x := by
  simp only [nativeCCZWord, runLayer_append_native, run_parityPair, run_parityTriple, run_three_phaseGates]
  cases x i <;> cases x j <;> cases x k <;> simp
  all_goals
    ring_nf
    simp [eighthPhase_pow_four, eighthPhase_pow_sixteen]

/-- Encode one native gate in the Clifford+T model of prover circuits. The distinct-wire
condition of a legal CCZ supplies the well-formed CNOT instructions. -/
def nativeGateWord {n : ℕ} (g : RealInstr n) : List (Instr n) :=
  match g with
  | .h i => [.h i]
  | .ccz i j k => if h : i ≠ j ∧ i ≠ k ∧ j ≠ k then nativeCCZWord i j k h.1 h.2.1 h.2.2 else []

private theorem nativeGateWord_embed {n m : ℕ} (e : Fin n ↪ Fin m) (g : RealInstr n) :
    nativeGateWord (g.embed e) = (nativeGateWord g).map (Steane.embedInstr e) := by
  cases g with
  | h i => rfl
  | ccz i j k =>
    have hEq : (e i ≠ e j ∧ e i ≠ e k ∧ e j ≠ e k) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
      by simp only [e.injective.ne_iff]
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp [RealInstr.embed, nativeGateWord, dif_pos h, dif_pos (hEq.mpr h),
        nativeCCZWord, parityPair, parityTriple, Steane.embedInstr]
    · simp [RealInstr.embed, nativeGateWord, dif_neg h]

theorem nativeGateWord_length {n : ℕ} (g : RealInstr n) : (nativeGateWord g).length ≤ 35 := by
  cases g with
  | h => simp [nativeGateWord]
  | ccz => simp only [nativeGateWord]; split <;> simp [nativeCCZWord_length]

theorem runLayer_nativeGateWord {n : ℕ} (g : RealInstr n) (hg : g.DistinctWires)
    (ψ : Qubits n → ℝ) :
    runLayer (nativeGateWord g) (fun x => (ψ x : ℂ)) = fun x => (g.apply ψ x : ℂ) := by
  funext x
  cases g with
  | h i =>
    change apply1 hMat i (fun x => (ψ x : ℂ)) x = _
    cases hx : x i <;> simp [apply1, hMat, RealInstr.apply, hx] <;> ring
  | ccz i j k =>
    have h : i ≠ j ∧ i ≠ k ∧ j ≠ k := hg
    rw [nativeGateWord, dif_pos h, run_nativeCCZWord]
    by_cases hx : (x i && x j && x k) = true <;> simp [RealInstr.apply, hx]

/-- Put the native H/CCZ gates into the published layered prover instruction model. -/
def nativeLayeredWord {n : ℕ} (word : List (RealInstr n)) : Layered n :=
  singletonLayers [word.flatMap nativeGateWord]

/-- Translation from real gates to the prover gate set commutes with relocation. -/
theorem nativeLayeredWord_embed {n m : ℕ} (e : Fin n ↪ Fin m) (word : List (RealInstr n)) :
    nativeLayeredWord (word.map (RealInstr.embed e)) =
      Steane.embedCircuit e (nativeLayeredWord word) := by
  have hw : (word.map (RealInstr.embed e)).flatMap nativeGateWord =
      (word.flatMap nativeGateWord).map (Steane.embedInstr e) := by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr (fun g _ => nativeGateWord_embed e g)
  simp [nativeLayeredWord, hw, Steane.embedCircuit, singletonLayers, List.map_map, Function.comp_def]

theorem nativeLayeredWord_valid {n : ℕ} (word : List (RealInstr n)) :
    ∀ l ∈ nativeLayeredWord word, LayerOk l := singletonLayers_layerOk _

theorem nativeLayeredWord_numInstr {n : ℕ} (word : List (RealInstr n)) :
    numInstr (nativeLayeredWord word) ≤ 35 * word.length := by
  rw [nativeLayeredWord, singletonLayers_numInstr]
  change (word.flatMap nativeGateWord).length ≤ 35 * word.length
  induction word with
  | nil => simp
  | cons g gs ih =>
    have h := nativeGateWord_length g
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem runLayer_nativeGateWords {n : ℕ} (word : List (RealInstr n))
    (hWord : ∀ g ∈ word, g.DistinctWires) (ψ : Qubits n → ℝ) :
    runLayer (word.flatMap nativeGateWord) (fun x => (ψ x : ℂ)) =
      fun x => (RealInstr.evalWord word ψ x : ℂ) := by
  induction word generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, runLayer_append_native, runLayer_nativeGateWord g (hWord _ List.mem_cons_self)]
    exact ih (fun k hk => hWord k (List.mem_cons_of_mem _ hk)) (g.apply ψ)

theorem runLayered_nativeLayeredWord {n : ℕ} (word : List (RealInstr n))
    (hWord : ∀ g ∈ word, g.DistinctWires) (ψ : Qubits n → ℝ) :
    runLayered (nativeLayeredWord word) (fun x => (ψ x : ℂ)) =
      fun x => (RealInstr.evalWord word ψ x : ℂ) := by
  rw [nativeLayeredWord, singletonLayers_run]
  exact runLayer_nativeGateWords word hWord ψ

end QSampVerif
