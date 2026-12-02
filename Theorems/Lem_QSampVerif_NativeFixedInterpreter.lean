import Definitions.QSampVerif_SteaneEncoder
import Theorems.Lem_QSampVerif_NativeControlledGates

set_option autoImplicit false

namespace QSampVerif.NativeFixedInterpreter

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

/-- A fixed dispatcher has one immutable flag per instruction and one clean auxiliary wire. -/
def width (n choices : ℕ) : ℕ := n + choices + 1

/-- The data wires occupy the initial register. -/
def dataWires (n choices : ℕ) : Fin n ↪ Fin (width n choices) := Fin.castLEEmb (by unfold width; omega)

/-- The program bits follow the data in the order of the static instruction table. -/
def flagWire (n choices : ℕ) (i : Fin choices) : Fin (width n choices) :=
  ⟨n + i.val, by have := i.isLt; unfold width; omega⟩

/-- The final wire is reusable scratch for controlled phases. -/
def scratch (n choices : ℕ) : Fin (width n choices) := ⟨n + choices, by unfold width; omega⟩

private theorem instruction_support {n choices : ℕ} (g : Instr n) (j : Fin (width n choices))
    (hj : j ∈ (Steane.embedInstr (dataWires n choices) g).support) : j.val < n := by
  have hn (i : Fin n) : (dataWires n choices i).val < n := i.isLt
  cases g with
  | h i =>
    have h : j = dataWires n choices i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hn i
  | s i =>
    have h : j = dataWires n choices i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hn i
  | t i =>
    have h : j = dataWires n choices i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hn i
  | x i =>
    have h : j = dataWires n choices i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hn i
  | cnot i k hik =>
    have h : j = dataWires n choices i ∨ j = dataWires n choices k := by
      simpa [Steane.embedInstr, Instr.support] using hj
    rcases h with rfl | rfl
    · exact hn i
    · exact hn k

private def tableEntry {n : ℕ} (table : List (Instr n)) (i : Fin table.length) :
    GuardedInstruction (width n table.length) (scratch n table.length) where
  flag := flagWire n table.length i
  gate := Steane.embedInstr (dataWires n table.length) (table.get i)
  flagFree := by
    intro hi
    have h := instruction_support (table.get i) _ hi
    change n + i.val < n at h
    omega
  ancillaFree := by
    intro hi
    have h := instruction_support (table.get i) _ hi
    change n + table.length < n at h
    omega
  distinct := by
    intro hi
    have h := congrArg Fin.val hi
    change n + i.val = n + table.length at h
    have := i.isLt
    omega

private def guardedTable {n : ℕ} (table : List (Instr n)) :=
  (List.finRange table.length).map (tableEntry table)

/-- Assemble a fixed circuit for a table of possible native instructions. -/
def circuit {n : ℕ} (table : List (Instr n)) : Layered (width n table.length) :=
  singletonLayers [guardedWord (guardedTable table)]

/-- In order, the instructions enabled by one assignment of the program bits. -/
def selected {n : ℕ} (table : List (Instr n)) (enabled : Fin table.length → Bool) : List (Instr n) :=
  (List.finRange table.length).filterMap (fun i => if enabled i then some (table.get i) else none)

private theorem flags_free {n : ℕ} (table : List (Instr n)) :
    ∀ a ∈ guardedTable table, ∀ b ∈ guardedTable table, a.flag ∉ b.gate.support := by
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  have h := instruction_support (table.get j) (flagWire n table.length i) hab
  change n + i.val < n at h
  omega

private theorem selection_embedded {n : ℕ} (table : List (Instr n)) (x : Qubits (width n table.length)) :
    selectedWord (guardedTable table) x = (selected table (x ∘ flagWire n table.length)).map
      (Steane.embedInstr (dataWires n table.length)) := by
  unfold selectedWord guardedTable selected
  rw [List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro i hi
  cases h : x (flagWire n table.length i) <;> simp [tableEntry, h]

/-- On each program-basis fiber, the fixed circuit executes the selected native word.
The data state may be entangled with the program and spectator wires. -/
theorem run_circuit {n : ℕ} (table : List (Instr n)) (ψ : QState (width n table.length))
    (x : Qubits (width n table.length)) (hScratch : x (scratch n table.length) = false) :
    runLayered (circuit table) ψ x =
      runLayer (selected table (x ∘ flagWire n table.length))
        (fun y => ψ (Steane.replaceBits (dataWires n table.length) x y)) (x ∘ dataWires n table.length) := by
  unfold circuit
  rw [singletonLayers_run]
  change runLayer (guardedWord (guardedTable table)) ψ x = _
  rw [run_guardedWord _ (flags_free table) ψ x hScratch, selection_embedded]
  have h := Steane.runEmbedded_apply (dataWires n table.length)
    [selected table (x ∘ flagWire n table.length)] ψ x
  simpa [Steane.embedCircuit, runLayered] using h

private theorem filterMap_one {α β : Type*} [DecidableEq α] (xs : List α)
    (hDistinct : xs.Nodup) (i : α) (hi : i ∈ xs) (f : α → β) :
    xs.filterMap (fun j => if j = i then some (f j) else none) = [f i] := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hDistinct
    by_cases hj : j = i
    · subst j
      have hEmpty : xs.filterMap (fun j => if j = i then some (f j) else none) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro k hk
        have hki : k ≠ i := fun he => hn (he ▸ hk)
        simp [hki]
      simp [hEmpty]
    · have hTail : i ∈ xs := (List.mem_cons.mp hi).resolve_left (Ne.symm hj)
      simpa [hj] using ih hd hTail

/-- A one-hot program input runs exactly its chosen instruction. -/
theorem run_oneHot {n : ℕ} (table : List (Instr n)) (i : Fin table.length)
    (ψ : QState (width n table.length)) (x : Qubits (width n table.length))
    (hScratch : x (scratch n table.length) = false)
    (hCode : ∀ j : Fin table.length, x (flagWire n table.length j) = decide (j = i)) :
    runLayered (circuit table) ψ x = (table.get i).apply
      (fun y => ψ (Steane.replaceBits (dataWires n table.length) x y)) (x ∘ dataWires n table.length) := by
  rw [run_circuit table ψ x hScratch]
  have hOne : selected table (x ∘ flagWire n table.length) = [table.get i] := by
    unfold selected
    simp only [Function.comp_apply, hCode, decide_eq_true_eq]
    exact filterMap_one _ (List.nodup_finRange _) i (List.mem_finRange i) (fun j => table.get j)
  rw [hOne]
  rfl

theorem circuit_valid {n : ℕ} (table : List (Instr n)) : ∀ l ∈ circuit table, LayerOk l := singletonLayers_layerOk _

theorem circuit_clean {n : ℕ} (table : List (Instr n)) (ψ : QState (width n table.length))
    (hψ : ∀ x : Qubits (width n table.length), x (scratch n table.length) = true → ψ x = 0)
    (x : Qubits (width n table.length)) (hX : x (scratch n table.length) = true) :
    runLayered (circuit table) ψ x = 0 := by
  unfold circuit
  rw [singletonLayers_run]
  exact guardedWord_clean (guardedTable table) ψ hψ x hX

theorem circuit_numInstr_le {n : ℕ} (table : List (Instr n)) : numInstr (circuit table) ≤ 75 * table.length := by
  rw [circuit, singletonLayers_numInstr]
  have h := guardedWord_length (guardedTable table)
  simpa [guardedTable, numInstr] using h

end QSampVerif.NativeFixedInterpreter
