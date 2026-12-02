import Theorems.Lem_QSampVerif_NativeProgramInterpreter
import Theorems.Lem_QSampVerif_NativeWireGather

set_option autoImplicit false

namespace QSampVerif.NativeProgrammableReadout

open QAlgorithms QAlgorithms.Complexity

/-- Data, fresh report bits, and a one-hot wire address for each report bit. -/
abbrev width (data reports : ℕ) := NativeProgramInterpreter.width (data + reports) reports data

private abbrev dataWire (data reports : ℕ) : Fin data ↪ Fin (data + reports) :=
  Fin.castAddEmb reports

private abbrev reportWire (data reports : ℕ) : Fin reports ↪ Fin (data + reports) :=
  Fin.natAddEmb data

/-- Ordered fixed report wires that may be measured by a RoundStep. -/
def report (data reports : ℕ) : Fin reports ↪ Fin (width data reports) :=
  (reportWire data reports).trans (NativeProgramInterpreter.dataWire (data + reports) reports data)

/-- No addressed source means that the already-initialized report is left at zero. -/
def address {data : ℕ} (selected : Option (Fin data)) (i : Fin data) : Bool :=
  decide (selected = some i)

theorem address_injective (data : ℕ) : Function.Injective (@address data) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have he := congrFun h j
      simp [address] at he
  | some i =>
    have he := congrFun h i
    have hi : b = some i := by simpa [address, eq_comm] using he
    exact hi.symm

private theorem disjoint_wires (data reports : ℕ) (i : Fin data) (j : Fin reports) :
    dataWire data reports i ≠ reportWire data reports j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = data + j.val at he
  have hi := i.isLt
  omega

private def cnot {data reports : ℕ} (s : Fin reports) (i : Fin data) : Instr (data + reports) :=
  .cnot (dataWire data reports i) (reportWire data reports s) (disjoint_wires data reports i s)

private def row {data reports : ℕ} (s : Fin reports) (i : Fin data) :
    NativeProgramInterpreter.Row (data + reports) reports data :=
  ⟨s, address (some i), cnot s i⟩

private def table (data reports : ℕ) : List (NativeProgramInterpreter.Row (data + reports) reports data) :=
  (List.finRange reports).flatMap (fun s => (List.finRange data).map (row s))

/-- Readouts are controlled by the runtime wire-address records. -/
def circuit (data reports : ℕ) : Layered (width data reports) :=
  NativeProgramInterpreter.circuit (table data reports)

/-- The readout effect on the underlying data and report register. It also
specifies how repeated source wires are handled. -/
def gatherLayout {data reports : ℕ} (route : Fin reports → Option (Fin data)) :
    NativeWireGather.Layout (data + reports) data reports :=
  ⟨dataWire data reports, reportWire data reports, disjoint_wires data reports, route⟩

private theorem filterMap_matches {α β : Type} [DecidableEq α] (xs : List α) (i : α) (g : α → β) :
    xs.filterMap (fun j => if i = j then some (g j) else none) = (xs.filter (· = i)).map g := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : i = j
    · subst j
      simp [ih]
    · simp [hj, Ne.symm hj, ih]

private theorem decode_slot {data reports : ℕ} (route : Fin reports → Option (Fin data)) (s : Fin reports) :
    ((List.finRange data).map (row s)).filterMap
      (fun r => if address (route r.slot) = r.code then some r.gate else none) =
      ((route s).map (cnot s)).toList := by
  rw [List.filterMap_map]
  have he : ((List.finRange data).filterMap (fun j => if address (route s) = address (some j)
      then some (cnot s j) else none)) =
      ((List.finRange data).filterMap (fun j => if route s = some j then some (cnot s j) else none)) := by
    apply List.filterMap_congr
    intro j _
    have h : address (route s) = address (some j) ↔ route s = some j :=
      (address_injective data).eq_iff
    simp only [h]
  change ((List.finRange data).filterMap (fun j => if address (route s) = address (some j)
    then some (cnot s j) else none)) = _
  rw [he]
  cases h : route s with
  | none => simp
  | some i =>
    simp only [Option.some.injEq, Option.map_some, Option.toList_some]
    rw [filterMap_matches, List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange data) (List.mem_finRange i)]
    rfl

private theorem decode_table {data reports : ℕ} (route : Fin reports → Option (Fin data)) :
    NativeProgramInterpreter.decodedWord (table data reports) (address ∘ route) =
      (List.finRange reports).filterMap (fun s => (route s).map (cnot s)) := by
  unfold NativeProgramInterpreter.decodedWord table
  rw [List.filterMap_flatMap]
  have h :
      ((List.finRange reports).flatMap fun s => ((List.finRange data).map (row s)).filterMap
        (fun r => if (address ∘ route) r.slot = r.code then some r.gate else none)) =
      (List.finRange reports).flatMap fun s => ((route s).map (cnot s)).toList :=
    List.flatMap_congr (fun s _ => decode_slot route s)
  rw [h]
  have hOpt (xs : List (Fin reports)) :
      (xs.flatMap fun s => ((route s).map (cnot s)).toList) =
        xs.filterMap (fun s => (route s).map (cnot s)) := by
    induction xs with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.flatMap_cons, List.filterMap_cons, ih]
      cases route s <;> rfl
  exact hOpt _

/-- Exact coherent readout routing on every supported program basis fiber. Only
the report wires change. They receive the XOR of their addressed source values. -/
theorem run_circuit {data reports : ℕ} (route : Fin reports → Option (Fin data))
    (ψ : QState (width data reports))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x → ψ x = 0)
    (x : Qubits (width data reports))
    (hx : ¬NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x)
    (hCode : ∀ s, NativeProgramInterpreter.readRecord (n := data + reports) x s = address (route s)) :
    runLayered (circuit data reports) ψ x =
      ψ (Steane.replaceBits (NativeProgramInterpreter.dataWire (data + reports) reports data) x
        (NativeWireGather.gatherBasis (gatherLayout route)
          (x ∘ NativeProgramInterpreter.dataWire (data + reports) reports data))) := by
  have hRead : NativeProgramInterpreter.readRecord (n := data + reports) x = address ∘ route := funext hCode
  rw [circuit, NativeProgramInterpreter.run_circuit _ ψ hψ x hx, hRead, decode_table]
  have h := NativeWireGather.run_circuit (gatherLayout route)
    (fun y => ψ (Steane.replaceBits (NativeProgramInterpreter.dataWire (data + reports) reports data) x y))
    (x ∘ NativeProgramInterpreter.dataWire (data + reports) reports data)
  rw [NativeWireGather.circuit, singletonLayers_run] at h
  exact h

/-- The source values that the requested report should contain. -/
def routedValue {data reports : ℕ} (route : Fin reports → Option (Fin data))
    (x : Qubits (width data reports)) : Qubits reports :=
  NativeWireGather.gathered (gatherLayout route)
    (x ∘ NativeProgramInterpreter.dataWire (data + reports) reports data)

/-- The report update changes only the measured bank. Data and address registers
remain in the same basis fiber. -/
theorem run_circuit_report {data reports : ℕ} (route : Fin reports → Option (Fin data))
    (ψ : QState (width data reports))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x → ψ x = 0)
    (x : Qubits (width data reports))
    (hx : ¬NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x)
    (hCode : ∀ s, NativeProgramInterpreter.readRecord (n := data + reports) x s = address (route s)) :
    runLayered (circuit data reports) ψ x =
      ψ (Steane.replaceBits (report data reports) x
        (fun s => xor (x (report data reports s)) (routedValue route x s))) := by
  rw [run_circuit route ψ hψ x hx hCode]
  apply congrArg ψ
  let emb := NativeProgramInterpreter.dataWire (data + reports) reports data
  let L := gatherLayout route
  let read := (fun s => xor (x (report data reports s)) (routedValue route x s))
  change Steane.replaceBits emb x (NativeWireGather.gatherBasis L (x ∘ emb)) =
    Steane.replaceBits (report data reports) x read
  funext j
  by_cases hData : ∃ k, emb k = j
  · obtain ⟨k, rfl⟩ := hData
    rw [Steane.replaceBits_inside]
    by_cases hReport : ∃ s, reportWire data reports s = k
    · obtain ⟨s, rfl⟩ := hReport
      exact (NativeWireGather.gatherBasis_output L (x ∘ emb) s).trans
        (Steane.replaceBits_inside (report data reports) x read s).symm
    · have hf : ¬∃ s, report data reports s = emb k := fun ⟨s, hs⟩ => hReport ⟨s, emb.injective hs⟩
      rw [NativeWireGather.gatherBasis_outside L _ _ hReport, Steane.replaceBits_outside _ _ _ _ hf]
      rfl
  · have hf : ¬∃ s, report data reports s = j := fun ⟨s, hs⟩ => hData ⟨reportWire data reports s, hs⟩
    rw [Steane.replaceBits_outside _ _ _ _ hData, Steane.replaceBits_outside _ _ _ _ hf]

/-- With clean report wires, every surviving output amplitude has exactly its
addressed source values in the report. This is the same computational-basis
projection as measuring the addressed data wires. -/
theorem run_circuit_cleanReport {data reports : ℕ} (route : Fin reports → Option (Fin data))
    (ψ : QState (width data reports))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x → ψ x = 0)
    (hReport : ∀ x, (∃ s, x (report data reports s) = true) → ψ x = 0)
    (x : Qubits (width data reports))
    (hx : ¬NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x)
    (hCode : ∀ s, NativeProgramInterpreter.readRecord (n := data + reports) x s = address (route s)) :
    runLayered (circuit data reports) ψ x =
      if x ∘ report data reports = routedValue route x then
        ψ (Steane.replaceBits (report data reports) x (fun _ => false)) else 0 := by
  classical
  rw [run_circuit_report route ψ hψ x hx hCode]
  by_cases he : x ∘ report data reports = routedValue route x
  · rw [if_pos he]
    have hf : (fun s => xor (x (report data reports s)) (routedValue route x s)) = fun _ => false := by
      funext s
      rw [← he]
      change xor (x (report data reports s)) (x (report data reports s)) = false
      cases x (report data reports s) <;> rfl
    rw [hf]
  · rw [if_neg he]
    apply hReport
    have hn : ¬∀ s, x (report data reports s) = routedValue route x s := fun h => he (funext h)
    obtain ⟨s, hs⟩ := not_forall.mp hn
    refine ⟨s, ?_⟩
    rw [Steane.replaceBits_inside]
    cases h1 : x (report data reports s) <;> cases h2 : routedValue route x s <;> simp_all

theorem circuit_valid (data reports : ℕ) : ∀ l ∈ circuit data reports, LayerOk l :=
  NativeProgramInterpreter.circuit_valid _

theorem circuit_numInstr_le (data reports : ℕ) :
    numInstr (circuit data reports) ≤ reports * data * (2 * (2 + 35 * (126 * (data + 1) + 92)) + 75) := by
  have hLen (xs : List (Fin reports)) : (xs.flatMap fun s => (List.finRange data).map (row s)).length =
      xs.length * data := by
    induction xs with
    | nil => simp
    | cons s ss ih => simp [ih, Nat.add_mul, Nat.add_comm]
  have ht : (table data reports).length = reports * data := by
    simpa only [table, List.length_finRange] using hLen (List.finRange reports)
  simpa only [circuit, ht] using NativeProgramInterpreter.circuit_numInstr_le (table data reports)

end QSampVerif.NativeProgrammableReadout
