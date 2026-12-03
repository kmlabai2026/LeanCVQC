import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_NativeWireGather

set_option autoImplicit false

namespace QSampVerif.NativeCopySerialization

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic

/-- An ordered list of fixed two-wire copies. -/
def circuit {n m : ℕ} (wires : Fin m → Fin 2 ↪ Fin n) : Layered n :=
  (List.finRange m).flatMap (fun i => Steane.embedCircuit (wires i) NativeWireGather.copyTemplate)

theorem circuit_eq_gather_map {n k m : ℕ} (L : NativeWireGather.Layout n k m) (route : Fin m → Fin k)
    (h : ∀ i, L.route i = some (route i)) :
    circuit (fun i => NativeWireGather.pairEmbedding (L.input (route i)) (L.output i) (L.disjoint (route i) i)) =
      NativeWireGather.circuit L := by
  rw [NativeWireGather.circuit_eq_templates, circuit]
  simp only [h]

theorem circuit_eq_gather {n m : ℕ} (L : NativeWireGather.Layout n m m) (h : ∀ i, L.route i = some i) :
    circuit (fun i => NativeWireGather.pairEmbedding (L.input i) (L.output i) (L.disjoint i i)) =
      NativeWireGather.circuit L :=
  circuit_eq_gather_map L id h

/-- Uniformly serialize the copy circuit when the number of copies and both
addresses of every copy are given by certified unary programs. -/
theorem circuit_polytime {D : Type} {k : ℕ} {width : D → ℕ}
    (args : D → Fin k → ℕ) {count : (Fin k → ℕ) → ℕ} (hCount : HasProgram count)
    (wires : ∀ d, Fin (count (args d)) → Fin 2 ↪ Fin (width d))
    (value : Fin 2 → (Fin (k + 1) → ℕ) → ℕ) (hValue : ∀ j, HasProgram (value j))
    (he : ∀ d i j, value j (Fin.snoc (args d) i.val) = (wires d i j).val) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = encCirc (singletonLayers (circuit (wires d))) := by
  let rows := Σ d, Fin (count (args d))
  let rowArgs (r : rows) : Fin (k + 1) → ℕ := Fin.snoc (args r.1) r.2.val
  let rowWires (r : rows) := wires r.1 r.2
  let options (_ : Fin 1) := [NativeWireGather.copyTemplate]
  obtain ⟨emit, hEmit, hEmitted⟩ := NativeTemplateStream.jobs_polytime rowArgs rowWires value hValue
    (fun r j => he r.1 r.2 j) options (index := fun _ => 0) (constant 0) (fun _ => by decide)
  obtain ⟨allRows, hRows, hRowsSpec⟩ := NativeTemplateStream.indexedTupleRows_polytime hEmit hCount
  obtain ⟨build, hBuild, hBuilt⟩ := instantiateCircuitTemplates_polytime
  refine ⟨build ∘ allRows, hBuild.comp hRows, fun d => ?_⟩
  let jobs : List (CircuitTemplate (width d)) :=
    (List.finRange (count (args d))).map (fun i => ⟨2, wires d i, NativeWireGather.copyTemplate⟩)
  have hJobs : allRows (input (args d)) = tup (jobs.map CircuitTemplate.input) := by
    rw [hRowsSpec, ← TicketRows.finRange_values, List.flatMap_map]
    simp only [jobs, List.map_map, tup, List.flatMap_map, Function.comp_def]
    apply List.flatMap_congr
    intro i hi
    have h := hEmitted ⟨d, i⟩
    simpa [rowArgs, rowWires, options, NativeTemplateStream.jobs, tup] using h
  change build (allRows (input (args d))) = _
  rw [hJobs, hBuilt]
  simp only [jobs, circuit, List.map_map, List.flatMap_def, Function.comp_def,
    CircuitTemplate.instantiated]

end QSampVerif.NativeCopySerialization
