import Theorems.Lem_QSampVerif_NativeControlledGates

set_option autoImplicit false

namespace QSampVerif.NativeControlledGates

open QAlgorithms QAlgorithms.Complexity

private theorem offSupport {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin m) (h : ∀ j, i ≠ e j)
    (g : Instr n) : i ∉ (Steane.embedInstr e g).support := by
  cases g <;> simp [Steane.embedInstr, Instr.support, h]

structure ControlledWordLayout (n m : ℕ) where
  data : Fin n ↪ Fin m
  control : Fin m
  scratch : Fin m
  controlOffData : ∀ i, control ≠ data i
  scratchOffData : ∀ i, scratch ≠ data i
  distinct : control ≠ scratch

variable {n m : ℕ}

private def ControlledWordLayout.entry (L : ControlledWordLayout n m) (g : Instr n) : GuardedInstruction m L.scratch where
  flag := L.control
  gate := Steane.embedInstr L.data g
  flagFree := offSupport _ L.control L.controlOffData g
  ancillaFree := offSupport _ L.scratch L.scratchOffData g
  distinct := L.distinct

private def ControlledWordLayout.guards (L : ControlledWordLayout n m) (word : List (Instr n)) :=
  word.map L.entry

/-- A single control enables an entire native word. The same clean scratch
wire is shared by every controlled instruction. -/
def ControlledWordLayout.circuit (L : ControlledWordLayout n m) (word : List (Instr n)) : Layered m :=
  singletonLayers [guardedWord (L.guards word)]

/-- Relocating a controlled word preserves its gates, control and scratch wire. -/
theorem ControlledWordLayout.circuit_place {p q : ℕ} (L : ControlledWordLayout n m)
    (R : ControlledWordLayout p q) (e : Fin n ↪ Fin p) (f : Fin m ↪ Fin q)
    (hData : ∀ i, R.data (e i) = f (L.data i)) (hControl : R.control = f L.control)
    (hScratch : R.scratch = f L.scratch) (word : List (Instr n)) :
    R.circuit (word.map (Steane.embedInstr e)) = Steane.embedCircuit f (L.circuit word) := by
  have hGate (g : Instr n) : Steane.embedInstr R.data (Steane.embedInstr e g) =
      Steane.embedInstr f (Steane.embedInstr L.data g) := by
    cases g <;> simp only [Steane.embedInstr,hData]
  have hRelocate (a : GuardedInstruction m L.scratch) (flag scratch : Fin q) (g : Instr q)
      (hf : flag ∉ g.support) (ha : scratch ∉ g.support) (hfa : flag ≠ scratch)
      (hf' : flag = f a.flag) (ha' : scratch = f L.scratch) (hg' : g = Steane.embedInstr f a.gate) :
      controlledInstr flag scratch g hf ha hfa =
        (controlledInstr a.flag L.scratch a.gate a.flagFree a.ancillaFree a.distinct).map
          (Steane.embedInstr f) := by
    subst flag scratch g
    apply controlledInstr_embed
  have hEntry (g : Instr n) :
      let a := L.entry g
      let b := R.entry (Steane.embedInstr e g)
      controlledInstr b.flag R.scratch b.gate b.flagFree b.ancillaFree b.distinct =
        (controlledInstr a.flag L.scratch a.gate a.flagFree a.ancillaFree a.distinct).map
          (Steane.embedInstr f) := by
    exact hRelocate (L.entry g) _ _ _ _ _ _ hControl hScratch (hGate g)
  have hWord : guardedWord (R.guards (word.map (Steane.embedInstr e))) =
      (guardedWord (L.guards word)).map (Steane.embedInstr f) := by
    induction word with
    | nil => rfl
    | cons g gs ih =>
      simp only [ControlledWordLayout.guards, guardedWord, List.map_cons, List.flatMap_cons,
        List.map_append] at ih ⊢
      rw [hEntry g, ih]
  rw [ControlledWordLayout.circuit, hWord]
  simp only [ControlledWordLayout.circuit, singletonLayers, List.flatten_cons, List.flatten_nil,
    List.append_nil, Steane.embedCircuit, List.map_map]
  rfl

theorem ControlledWordLayout.circuit_valid (L : ControlledWordLayout n m) (word : List (Instr n)) :
    ∀ l ∈ L.circuit word, LayerOk l := singletonLayers_layerOk _

theorem ControlledWordLayout.circuit_numInstr_le (L : ControlledWordLayout n m) (word : List (Instr n)) :
    numInstr (L.circuit word) ≤ 75 * word.length := by
  rw [ControlledWordLayout.circuit, singletonLayers_numInstr]
  simpa [numInstr, ControlledWordLayout.guards] using guardedWord_length (L.guards word)

theorem ControlledWordLayout.run (L : ControlledWordLayout n m) (word : List (Instr n)) (ψ : QState m)
    (x : Qubits m) (hZero : x L.scratch = false) :
    runLayered (L.circuit word) ψ x = if x L.control then runLayer (word.map (Steane.embedInstr L.data)) ψ x else ψ x := by
  have hAll (a : GuardedInstruction m L.scratch) (ha : a ∈ L.guards word)
      (b : GuardedInstruction m L.scratch) (hb : b ∈ L.guards word) : a.flag ∉ b.gate.support := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
    exact offSupport L.data L.control L.controlOffData u
  have hWord : selectedWord (L.guards word) x = if x L.control then word.map (Steane.embedInstr L.data) else [] := by
    simp only [selectedWord, ControlledWordLayout.guards, List.filterMap_map]
    change word.filterMap (fun g => if x L.control then some (Steane.embedInstr L.data g) else none) = _
    cases x L.control <;> simp [List.filterMap_none, List.filterMap_eq_map']
  rw [ControlledWordLayout.circuit, singletonLayers_run]
  change runLayer (guardedWord (L.guards word)) ψ x = _
  rw [run_guardedWord _ hAll _ _ hZero, hWord]
  cases x L.control <;> rfl

theorem ControlledWordLayout.clean (L : ControlledWordLayout n m) (word : List (Instr n)) (ψ : QState m)
    (hψ : ∀ x, x L.scratch = true → ψ x = 0) (x : Qubits m) (hX : x L.scratch = true) :
    runLayered (L.circuit word) ψ x = 0 := by
  rw [ControlledWordLayout.circuit, singletonLayers_run]
  exact guardedWord_clean _ _ hψ _ hX

end QSampVerif.NativeControlledGates
