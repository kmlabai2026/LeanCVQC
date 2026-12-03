import Theorems.Lem_QSampVerif_NativeProtectedHistory

set_option autoImplicit false
set_option maxRecDepth 2700

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open HNTest (historyMixingWire)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A native instruction placed by a wire embedding can only change a wire
in that embedding. -/
theorem embedded_target_mem {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    {l : List (Instr m)} (hl : l ∈ Steane.embedCircuit e c) {g : Instr m} (hg : g ∈ l)
    {u : Fin m} (hu : historyMixingWire g = some u) : u ∈ Set.range e := by
  rcases List.mem_map.mp hl with ⟨l, _, rfl⟩
  rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
  cases g <;> simp only [Steane.embedInstr,historyMixingWire,Option.some.injEq] at hu <;>
    first | exact ⟨_,hu⟩ | cases hu

/-- A reversible gather only changes its output wires even when its
sources include a measured report or a quantum control. -/
theorem gather_target_mem {n inputs outputs : ℕ} (L : NativeWireGather.Layout n inputs outputs)
    {l : List (Instr n)} (hl : l ∈ NativeWireGather.circuit L) {g : Instr n} (hg : g ∈ l)
    {u : Fin n} (hu : historyMixingWire g = some u) : u ∈ Set.range L.output := by
  rw [NativeWireGather.circuit_eq_templates] at hl
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hl
  cases hRoute : L.route j with
  | none => simp only [hRoute, List.not_mem_nil] at hj
  | some i =>
    simp only [hRoute, NativeWireGather.copyTemplate_embed, List.mem_singleton] at hj
    subst l
    rcases List.mem_singleton.mp hg with rfl
    exact ⟨j, Option.some.inj hu⟩

/-- Rendering a symbolic input preserves all wires outside its declared
destinations. -/
theorem circuit_target_mem {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape)
    {l : List (Instr m)} (hl : l ∈ circuit L w) {g : Instr m} (hg : g ∈ l)
    {u : Fin m} (hu : historyMixingWire g = some u) : u ∈ Set.range L.destination := by
  unfold circuit at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact gather_target_mem _ hl hg hu
  · simp only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil] at hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    obtain rfl := List.mem_singleton.mp hg
    change i ∈ (List.finRange slots).filterMap _ at hi
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hi
    split at hk
    · exact ⟨k, (Option.some.inj hk).trans (Option.some.inj hu)⟩
    · cases hk

/-- The complete padded formatter changes only its allocated workspace,
including initial symbolic input loading. -/
theorem programCircuit_target_mem {m tape : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ q, Fintype (M.tm.Γ q)] (cap t : ℕ)
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t)) (w : Template tape)
    {l : List (Instr m)} (hl : l ∈ programCircuit M cap t L w) {g : Instr m} (hg : g ∈ l)
    {u : Fin m} (hu : historyMixingWire g = some u) : u ∈ Set.range L.work := by
  unfold programCircuit at hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨j, hj⟩ := circuit_target_mem _ _ hl hg hu
    exact ⟨Padded.inputWire M.toTM2ComputableAux cap t j, hj⟩
  · exact embedded_target_mem L.work _ hl hg hu

/-- Running the complete private prepass targets only its program slots. -/
theorem programListCircuit_target_mem {m tape jobs : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ q, Fintype (M.tm.Γ q)]
    (cap t : ℕ) (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) {l : List (Instr m)} (hl : l ∈ programListCircuit M cap t L w)
    {g : Instr m} (hg : g ∈ l) {u : Fin m} (hu : historyMixingWire g = some u) :
    u ∈ Set.range L.workspace := by
  change l ∈ (List.finRange jobs).flatMap (fun i => programCircuit M cap t (L.slot i) (w i)) at hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
  obtain ⟨j, hj⟩ := programCircuit_target_mem M cap t (L.slot i) (w i) hi hg hu
  exact ⟨(i,j),hj⟩

end QSampVerif.NativeTapeTemplate
