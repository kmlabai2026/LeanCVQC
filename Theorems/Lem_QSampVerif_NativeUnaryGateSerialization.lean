import Theorems.Lem_QSampVerif_NativeRoundSerializer

set_option autoImplicit false

namespace QSampVerif.NativeUnaryGateSerialization

open QAlgorithms.Complexity NativeRoundSerializer

private def atWire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim ..⟩

/-- Apply the same fixed one-qubit circuit at each address in an ordered list. -/
def circuit {n : ℕ} (p : Layered 1) (wires : List (Fin n)) : Layered n :=
  wires.flatMap (fun i => Steane.embedCircuit (atWire i) p)

theorem circuit_single {n : ℕ} (g : Instr 1) (wires : List (Fin n)) :
    circuit [[g]] wires = wires.map (fun i => [Steane.embedInstr (atWire i) g]) := by
  induction wires with
  | nil => rfl
  | cons i rest ih =>
    change [Steane.embedInstr (atWire i) g] :: circuit [[g]] rest = _
    rw [ih, List.map_cons]

/-- Compile a common single-wire template over a serialized unary address list. -/
theorem circuit_polytime (p : Layered 1) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (wires : List (Fin n)),
      f (wireList wires) = encCirc (singletonLayers (circuit p wires)) := by
  let job (s : Str) := selfDelim (tup [selfDelim s, encCirc p])
  have hConst : PolyTimeComputable (fun _ : Str => encCirc p) := by
    convert StringTransducers.rewriteBits_polytime (encCirc p) [] (fun _ => []) using 1
    funext w
    simp [StringTransducers.rewriteBits]
  have hJob : PolyTimeComputable job := StringTransducers.selfDelim_polytime.comp
    (StringTransducers.selfDelim_polytime.tup2 hConst)
  obtain ⟨jobs, hJobs, hJs⟩ := StackMachineComposition.TupleMap.map_polytime hJob
  obtain ⟨run, hRun, hRs⟩ := instantiateCircuitTemplates_polytime
  refine ⟨run ∘ jobs, hRun.comp hJobs, fun n wires => ?_⟩
  let js := wires.map (fun i => (⟨1, atWire i, p⟩ : CircuitTemplate n))
  have hList : jobs (wireList wires) = tup (js.map CircuitTemplate.input) := by
    rw [wireList, hJs]
    simp only [js, tup, List.flatMap_map, List.map_map, Function.comp_def]
    apply List.flatMap_congr
    intro i _
    change job (unary i.val) = selfDelim (tup [wireList (List.ofFn (atWire i)), encCirc p])
    have hh : wireList (List.ofFn (atWire i)) = selfDelim (unary i.val) := by
      simp [wireList, atWire, List.ofFn_succ, tup]
      rfl
    rw [hh]
  change run (jobs (wireList wires)) = _
  rw [hList, hRs]
  simp only [js, CircuitTemplate.instantiated, circuit, List.map_map, Function.comp_def, List.flatMap_def]

@[simp] theorem h_family {n : ℕ} (wires : List (Fin n)) :
    circuit [[Instr.h 0]] wires = (wires.map Instr.h).map (fun g => [g]) := by
  rw [circuit_single, List.map_map]
  rfl

@[simp] theorem x_family {n : ℕ} (wires : List (Fin n)) :
    circuit [[Instr.x 0]] wires = (wires.map Instr.x).map (fun g => [g]) := by
  rw [circuit_single, List.map_map]
  rfl

end QSampVerif.NativeUnaryGateSerialization
