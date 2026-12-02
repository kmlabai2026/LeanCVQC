import Theorems.Lem_QSampVerif_NativeParallelLookup
import Theorems.Lem_QSampVerif_NativeWireGather

set_option autoImplicit false

namespace QSampVerif.NativeRoutedLookup

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire selectionWire zeroWire carryWire)
open NativeWireGather (gatherBasis gathered)

/-- Route immutable source bits to the record inputs of a fixed parallel lookup.
The gather destinations enumerate the lookup's records in slot order. -/
structure Layout (m inputs outputs bits : ℕ) where
  lookup : Fin (NativeProgramInterpreter.width outputs outputs bits) ↪ Fin m
  gather : NativeWireGather.Layout m inputs (outputs * bits)
  destination : ∀ (i : Fin outputs) (j : Fin bits),
    gather.output (finProdFinEquiv (i, j)) = lookup (recordWire outputs outputs bits i j)
  input_ne_data : ∀ j k, gather.input j ≠ lookup (NativeProgramInterpreter.dataWire outputs outputs bits k)

variable {m inputs outputs bits : ℕ}

/-- The destinations of the lookup's result bits in the ambient register. -/
def dataWire (L : Layout m inputs outputs bits) : Fin outputs ↪ Fin m :=
  (NativeProgramInterpreter.dataWire outputs outputs bits).trans L.lookup

private theorem recordBounds (i : Fin outputs) (j : Fin bits) :
    outputs ≤ (recordWire outputs outputs bits i j).val ∧
    (recordWire outputs outputs bits i j).val < outputs + outputs * bits := by
  have hi := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt i.isLt)
  have hj := j.isLt
  rw [Nat.succ_mul] at hi
  change outputs ≤ outputs + i.val * bits + j.val ∧
    outputs + i.val * bits + j.val < outputs + outputs * bits
  omega

private theorem gather_ne_workspace (L : Layout m inputs outputs bits)
    (w : Fin (NativeProgramInterpreter.width outputs outputs bits)) (hw : outputs + outputs * bits ≤ w.val) :
    ¬∃ i, L.gather.output i = L.lookup w := by
  rintro ⟨i, hi⟩
  obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [L.destination] at hi
  have hEq := congrArg Fin.val (L.lookup.injective hi)
  have hLt := (recordBounds s j).2
  omega

private theorem dataFree (L : Layout m inputs outputs bits) (i : Fin outputs) (j : Fin (outputs * bits)) :
    dataWire L i ≠ L.gather.output j := by
  obtain ⟨⟨s, t⟩, rfl⟩ := finProdFinEquiv.surjective j
  intro he
  rw [L.destination] at he
  have h := congrArg Fin.val (L.lookup.injective he)
  change i.val = (recordWire outputs outputs bits s t).val at h
  have hi := i.isLt
  have hb := (recordBounds s t).1
  omega

/-- The lookup scratch is clean independently of the temporary input records. -/
def dirty (L : Layout m inputs outputs bits) (x : Qubits m) : Prop :=
  NativeProgramInterpreter.dirty (n := outputs) (slots := outputs) (bits := bits) (x ∘ L.lookup)

private theorem gather_preserves_dirty (L : Layout m inputs outputs bits) (x : Qubits m) :
    dirty L (gatherBasis L.gather x) ↔ dirty L x := by
  have hZero := NativeWireGather.gatherBasis_outside L.gather x
    (L.lookup (zeroWire outputs outputs bits))
    (gather_ne_workspace L _ (by change outputs + outputs * bits ≤ outputs + outputs * bits + bits + 3; omega))
  have hSelect := NativeWireGather.gatherBasis_outside L.gather x
    (L.lookup (selectionWire outputs outputs bits))
    (gather_ne_workspace L _ (by exact le_rfl))
  have hCarry (i : Fin (bits + 2)) := NativeWireGather.gatherBasis_outside L.gather x
    (L.lookup (carryWire outputs outputs bits i))
    (gather_ne_workspace L _ (by change outputs + outputs * bits ≤ outputs + outputs * bits + 1 + i.val; omega))
  simp only [dirty, NativeProgramInterpreter.dirty, Function.comp_apply, hZero, hSelect, hCarry]

private theorem restrict_replace {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n) :
    Steane.replaceBits e x y ∘ e = y := funext (Steane.replaceBits_inside e x y)

private theorem replace_nested {k n m : ℕ} (e : Fin k ↪ Fin n) (f : Fin n ↪ Fin m) (x : Qubits m)
    (y : Qubits k) :
    Steane.replaceBits f x (Steane.replaceBits e (x ∘ f) y) = Steane.replaceBits (e.trans f) x y := by
  funext j
  by_cases h₁ : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := h₁
    rw [Steane.replaceBits_inside]
    by_cases h₂ : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := h₂
      exact (Steane.replaceBits_inside _ _ _ a).trans (Steane.replaceBits_inside (e.trans f) x y a).symm
    · have h₃ : ¬∃ a, (e.trans f) a = f i := fun ⟨a, ha⟩ => h₂ ⟨a, f.injective ha⟩
      rw [Steane.replaceBits_outside _ _ _ _ h₂, Steane.replaceBits_outside _ _ _ _ h₃]
      rfl
  · have h₂ : ¬∃ a, (e.trans f) a = j := fun ⟨a, ha⟩ => h₁ ⟨e a, ha⟩
    rw [Steane.replaceBits_outside _ _ _ _ h₁, Steane.replaceBits_outside _ _ _ _ h₂]

/-- The lookup sees the original record XOR the gathered sources. For an
initialized record this is exactly the selected source bit or the constant zero. -/
def record (L : Layout m inputs outputs bits) (x : Qubits m) (i : Fin outputs) (j : Fin bits) : Bool :=
  xor (x (L.lookup (recordWire outputs outputs bits i j))) (gathered L.gather x (finProdFinEquiv (i, j)))

private theorem record_eq (L : Layout m inputs outputs bits) (x : Qubits m) (i : Fin outputs) :
    NativeProgramInterpreter.readRecord (n := outputs) (gatherBasis L.gather x ∘ L.lookup) i = record L x i := by
  funext j
  change gatherBasis L.gather x (L.lookup (recordWire outputs outputs bits i j)) = _
  rw [← L.destination, NativeWireGather.gatherBasis_output]
  unfold record
  rw [L.destination]

/-- Populate the lookup records, toggle the output bits, and erase the temporary
record changes by replaying the original gather. -/
def circuit (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool) : Layered m :=
  NativeWireGather.circuit L.gather ++ Steane.embedCircuit L.lookup (NativeParallelLookup.circuit f) ++
    NativeWireGather.circuit L.gather

private theorem run_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private theorem run_embedded (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (ψ : QState m) (hψ : ∀ x, dirty L x → ψ x = 0) (x : Qubits m) (hx : ¬dirty L x) :
    runLayered (Steane.embedCircuit L.lookup (NativeParallelLookup.circuit f)) ψ x =
      ψ (Steane.replaceBits (dataWire L) x (fun i => xor (x (dataWire L i))
        (f i (NativeProgramInterpreter.readRecord (n := outputs) (x ∘ L.lookup) i)))) := by
  rw [Steane.runEmbedded_apply]
  have hFiber (y : Qubits (NativeProgramInterpreter.width outputs outputs bits))
      (hy : NativeProgramInterpreter.dirty (n := outputs) (slots := outputs) (bits := bits) y) :
      ψ (Steane.replaceBits L.lookup x y) = 0 :=
    hψ _ (by simpa only [dirty, restrict_replace] using hy)
  rw [NativeParallelLookup.run_circuit f _ hFiber _ hx]
  simp only [replace_nested]
  rfl

/-- The routed lookup applies the requested Boolean updates, leaving the source
register, program records and scratch unchanged. It acts coherently on all fibers. -/
theorem run_circuit (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (ψ : QState m) (hψ : ∀ x, dirty L x → ψ x = 0) (x : Qubits m) (hx : ¬dirty L x) :
    runLayered (circuit L f) ψ x =
      ψ (Steane.replaceBits (dataWire L) x
        (fun i => xor (x (dataWire L i)) (f i (record L x i)))) := by
  let before := runLayered (NativeWireGather.circuit L.gather) ψ
  have hBefore : ∀ y, dirty L y → before y = 0 := by
    intro y hy
    exact (NativeWireGather.run_circuit _ _ _).trans (hψ _ ((gather_preserves_dirty L y).mpr hy))
  have hx' : ¬dirty L (gatherBasis L.gather x) := fun h => hx ((gather_preserves_dirty L x).mp h)
  rw [circuit, run_append, run_append, NativeWireGather.run_circuit]
  change runLayered (Steane.embedCircuit L.lookup (NativeParallelLookup.circuit f)) before
    (gatherBasis L.gather x) = _
  rw [run_embedded L f before hBefore _ hx']
  have hd (i : Fin outputs) : gatherBasis L.gather x (dataWire L i) = x (dataWire L i) :=
    NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨j, h⟩ => dataFree L i j h.symm)
  rw [show ∀ y, before y = ψ (gatherBasis L.gather y) from NativeWireGather.run_circuit _ _,
    NativeWireGather.gatherBasis_replace L.gather (dataWire L)
      (fun i j => (L.input_ne_data j i).symm) (dataFree L),
    NativeWireGather.gatherBasis_involution]
  simp only [hd, record_eq]

theorem circuit_clean (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (ψ : QState m) (hψ : ∀ x, dirty L x → ψ x = 0) (x : Qubits m) (hx : dirty L x) :
    runLayered (circuit L f) ψ x = 0 := by
  let before := runLayered (NativeWireGather.circuit L.gather) ψ
  have hFiber (y : Qubits (NativeProgramInterpreter.width outputs outputs bits))
      (hy : NativeProgramInterpreter.dirty (n := outputs) (slots := outputs) (bits := bits) y) :
      before (Steane.replaceBits L.lookup (gatherBasis L.gather x) y) = 0 := by
    rw [show ∀ z, before z = ψ (gatherBasis L.gather z) from NativeWireGather.run_circuit _ _]
    exact hψ _ ((gather_preserves_dirty L _).mpr (by simpa only [dirty, restrict_replace] using hy))
  have hx' : dirty L (gatherBasis L.gather x) := (gather_preserves_dirty L x).mpr hx
  rw [circuit, run_append, run_append, NativeWireGather.run_circuit, Steane.runEmbedded_apply]
  exact NativeParallelLookup.circuit_clean f _ hFiber _ hx'

private theorem numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

theorem embedCircuit_numInstr {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    numInstr (Steane.embedCircuit e c) = numInstr c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change (l.map (Steane.embedInstr e)).length + numInstr (Steane.embedCircuit e ls) = l.length + numInstr ls
    rw [List.length_map, ih]

/-- Routing contributes at most two CNOTs per input record bit. -/
theorem circuit_numInstr_le (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool) :
    numInstr (circuit L f) ≤ 2 * (outputs * bits) +
      outputs * 2 ^ bits * (2 * (2 + 35 * (126 * (bits + 1) + 92)) + 75) := by
  simp only [circuit, numInstr_append, embedCircuit_numInstr]
  have h₁ := NativeWireGather.circuit_numInstr_le L.gather
  have h₂ := NativeParallelLookup.circuit_numInstr_le f
  omega

private theorem records_injective (outputs bits : ℕ) :
    Function.Injective (fun i : Fin outputs × Fin bits => recordWire outputs outputs bits i.1 i.2) := by
  intro i j h
  apply finProdFinEquiv.injective
  apply Fin.ext
  have he := congrArg Fin.val h
  change outputs + i.1.val * bits + i.2.val = outputs + j.1.val * bits + j.2.val at he
  change i.2.val + bits * i.1.val = j.2.val + bits * j.1.val
  simpa only [Nat.mul_comm bits, Nat.add_comm] using
    (Nat.add_left_cancel (show outputs + (i.1.val * bits + i.2.val) =
      outputs + (j.1.val * bits + j.2.val) by simpa only [Nat.add_assoc] using he))

/-- A concrete layout with the input bank first, then the result register,
temporary records, and the reusable lookup scratch. -/
def onBanks (route : Fin outputs → Fin bits → Option (Fin inputs)) :
    Layout (inputs + NativeProgramInterpreter.width outputs outputs bits) inputs outputs bits where
  lookup := Fin.natAddEmb inputs
  gather := {
    input := Fin.castAddEmb _
    output := ⟨fun j => let i := finProdFinEquiv.symm j
                  (Fin.natAddEmb inputs) (recordWire outputs outputs bits i.1 i.2),
      (Fin.natAddEmb inputs).injective.comp ((records_injective outputs bits).comp finProdFinEquiv.symm.injective)⟩
    disjoint := by
      intro j k h
      have he := congrArg Fin.val h
      change j.val = inputs + (recordWire outputs outputs bits _ _).val at he
      have hn := j.isLt
      omega
    route := fun j => let i := finProdFinEquiv.symm j; route i.1 i.2 }
  destination := by
    intro i j
    change (Fin.natAddEmb inputs)
      (recordWire outputs outputs bits (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = _
    rw [Equiv.symm_apply_apply]
  input_ne_data := by
    intro j k h
    have he := congrArg Fin.val h
    change j.val = inputs + k.val at he
    have hn := j.isLt
    omega

/-- With the temporary records initialized to zero, every lookup slot reads the
indicated wires of the original input bank. -/
theorem onBanks_record (route : Fin outputs → Fin bits → Option (Fin inputs))
    (x : Qubits (inputs + NativeProgramInterpreter.width outputs outputs bits))
    (hZero : ∀ i j, x ((onBanks route).lookup (recordWire outputs outputs bits i j)) = false)
    (i : Fin outputs) (j : Fin bits) :
    record (onBanks route) x i j = ((route i j).map (x ∘ (Fin.castAddEmb _))).getD false := by
  rw [record, hZero, Bool.false_xor]
  change ((route (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2).map (x ∘ (Fin.castAddEmb _))).getD false = _
  rw [Equiv.symm_apply_apply]

private theorem support_embed {n m : ℕ} (e : Fin n ↪ Fin m) (g : Instr n) :
    (Steane.embedInstr e g).support = g.support.map e := by
  cases g <;> simp [Steane.embedInstr, Instr.support]

theorem embedCircuit_valid {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    (h : ∀ l ∈ c, LayerOk l) : ∀ l ∈ Steane.embedCircuit e c, LayerOk l := by
  intro l hl
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
  rw [LayerOk, List.pairwise_map]
  apply (h s hs).imp
  intro a b hab
  simpa only [support_embed, Finset.disjoint_map] using hab

theorem circuit_valid (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool) :
    ∀ l ∈ circuit L f, LayerOk l := by
  intro l hl
  simp only [circuit, List.mem_append] at hl
  rcases hl with (h | h) | h
  · exact NativeWireGather.circuit_valid _ _ h
  · exact embedCircuit_valid _ _ (NativeParallelLookup.circuit_valid f) _ h
  · exact NativeWireGather.circuit_valid _ _ h

end QSampVerif.NativeRoutedLookup
