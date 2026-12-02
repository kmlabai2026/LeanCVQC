import Definitions.QSampVerif_SteaneEncoder
import Theorems.Lem_QSampVerif_ProverNormalization

set_option autoImplicit false

namespace QSampVerif.NativeWireGather

open QAlgorithms QAlgorithms.Complexity

/-- Select a source for each destination in a disjoint register. Sources may
repeat. An absent source denotes the constant zero. -/
structure Layout (n inputs outputs : ℕ) where
  input : Fin inputs ↪ Fin n
  output : Fin outputs ↪ Fin n
  disjoint : ∀ i j, input i ≠ output j
  route : Fin outputs → Option (Fin inputs)

/-- The record written by a gather on zero-initialized destinations. -/
def gathered {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) (i : Fin outputs) : Bool :=
  ((L.route i).map (x ∘ L.input)).getD false

private noncomputable def gatherBasisFor {n inputs outputs : ℕ} (L : Layout n inputs outputs)
    (active : List (Fin outputs)) (x : Qubits n) : Qubits n :=
  Steane.replaceBits L.output x (fun i => xor (x (L.output i)) (if i ∈ active then gathered L x i else false))

/-- The reversible gather XORs the chosen source into each destination. -/
noncomputable def gatherBasis {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) : Qubits n :=
  gatherBasisFor L (List.finRange outputs) x

private theorem basisFor_input {n inputs outputs : ℕ} (L : Layout n inputs outputs) (active : List (Fin outputs))
    (x : Qubits n) (i : Fin inputs) : gatherBasisFor L active x (L.input i) = x (L.input i) :=
  Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => L.disjoint i j h.symm)

private theorem basisFor_outside {n inputs outputs : ℕ} (L : Layout n inputs outputs)
    (active : List (Fin outputs)) (x : Qubits n) (j : Fin n) (hj : ¬∃ i, L.output i = j) :
    gatherBasisFor L active x j = x j := Steane.replaceBits_outside _ _ _ _ hj

private theorem basisFor_output {n inputs outputs : ℕ} (L : Layout n inputs outputs)
    (active : List (Fin outputs)) (x : Qubits n) (i : Fin outputs) :
    gatherBasisFor L active x (L.output i) =
      xor (x (L.output i)) (if i ∈ active then gathered L x i else false) :=
  Steane.replaceBits_inside _ _ _ _

theorem gatherBasis_input {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) (i : Fin inputs) :
    gatherBasis L x (L.input i) = x (L.input i) := basisFor_input L _ x i

theorem gatherBasis_outside {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n)
    (j : Fin n) (hj : ¬∃ i, L.output i = j) : gatherBasis L x j = x j := basisFor_outside L _ x j hj

theorem gatherBasis_output {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) (i : Fin outputs) :
    gatherBasis L x (L.output i) = xor (x (L.output i)) (gathered L x i) := by
  simp only [gatherBasis, basisFor_output, List.mem_finRange, if_true]

theorem gathered_invariant {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n)
    (i : Fin outputs) : gathered L (gatherBasis L x) i = gathered L x i := by
  cases h : L.route i <;> simp [gathered, h, gatherBasis_input]

theorem gatherBasis_involution {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) :
    gatherBasis L (gatherBasis L x) = x := by
  funext j
  by_cases hj : ∃ i, L.output i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [gatherBasis_output, gathered_invariant, gatherBasis_output]
    cases x (L.output i) <;> cases gathered L x i <;> rfl
  · rw [gatherBasis_outside L _ j hj, gatherBasis_outside L _ j hj]

/-- Updating a disjoint register commutes with gathering. -/
theorem gatherBasis_replace {n inputs outputs k : ℕ} (L : Layout n inputs outputs) (e : Fin k ↪ Fin n)
    (hSrc : ∀ j i, e j ≠ L.input i) (hDst : ∀ j i, e j ≠ L.output i)
    (x : Qubits n) (y : Qubits k) :
    gatherBasis L (Steane.replaceBits e x y) = Steane.replaceBits e (gatherBasis L x) y := by
  funext w
  by_cases hw : ∃ j, e j = w
  · obtain ⟨j, rfl⟩ := hw
    rw [gatherBasis_outside L _ _ (fun ⟨i, hi⟩ => hDst j i hi.symm), Steane.replaceBits_inside,
      Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hw]
    by_cases ht : ∃ i, L.output i = w
    · obtain ⟨i, rfl⟩ := ht
      rw [gatherBasis_output, gatherBasis_output, Steane.replaceBits_outside _ _ _ _ hw]
      have hRead : (Steane.replaceBits e x y) ∘ L.input = x ∘ L.input := by
        funext j
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j', hj'⟩ => hSrc j' j hj')
      simp only [gathered, hRead]
    · rw [gatherBasis_outside L _ _ ht, gatherBasis_outside L _ _ ht,
        Steane.replaceBits_outside _ _ _ _ hw]


private def copyWord {n inputs outputs : ℕ} (L : Layout n inputs outputs) (active : List (Fin outputs)) :
    List (Instr n) :=
  active.filterMap (fun j => (L.route j).map (fun i => .cnot (L.input i) (L.output j) (L.disjoint i j)))

private theorem run_copyWord {n inputs outputs : ℕ} (L : Layout n inputs outputs) (active : List (Fin outputs))
    (hNo : active.Nodup) (ψ : QState n) (x : Qubits n) :
    runLayer (copyWord L active) ψ x = ψ (gatherBasisFor L active x) := by
  induction active generalizing ψ with
  | nil =>
    rw [show runLayer (copyWord L []) ψ x = ψ x from rfl]
    apply congrArg ψ
    simpa [gatherBasisFor, Function.comp_def] using (Steane.replaceBits_restrict L.output x).symm
  | cons j js ih =>
    rcases List.nodup_cons.mp hNo with ⟨hj, hTail⟩
    cases hRoute : L.route j with
    | none =>
      simp only [copyWord, List.filterMap_cons, hRoute, Option.map_none]
      change runLayer (copyWord L js) ψ x = _
      rw [ih hTail]
      apply congrArg ψ
      funext w
      by_cases hw : ∃ k, L.output k = w
      · obtain ⟨k, rfl⟩ := hw
        by_cases h : k = j
        · subst k
          simp [basisFor_output, hj, gathered, hRoute]
        · simp [basisFor_output, h]
      · simp [basisFor_outside L _ x w hw]
    | some i =>
      simp only [copyWord, List.filterMap_cons, hRoute, Option.map_some]
      change runLayer (copyWord L js) ((Instr.cnot (L.input i) (L.output j) (L.disjoint i j)).apply ψ) x = _
      rw [ih hTail]
      simp only [Instr.apply, cnotState, basisFor_input]
      apply congrArg ψ
      funext w
      by_cases hw : ∃ k, L.output k = w
      · obtain ⟨k, rfl⟩ := hw
        by_cases h : k = j
        · subst k
          simp [basisFor_output, hj, gathered, hRoute]
        · rw [Function.update_of_ne (fun he => h (L.output.injective he))]
          simp [basisFor_output, h]
      · have hne : w ≠ L.output j := fun h => hw ⟨j, h.symm⟩
        simp [basisFor_outside L _ x w hw, hne]

/-- A wire gather uses at most one native CNOT per destination. -/
def circuit {n inputs outputs : ℕ} (L : Layout n inputs outputs) : Layered n :=
  singletonLayers [copyWord L (List.finRange outputs)]

/-- The two ordered wires of a CNOT template. -/
def pairEmbedding {n : ℕ} (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]⟩

def copyTemplate : Layered 2 := [[.cnot 0 1 (by decide)]]

theorem copyTemplate_embed {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    Steane.embedCircuit (pairEmbedding a b h) copyTemplate = [[.cnot a b h]] := rfl

/-- Each present gather route instantiates a fixed CNOT template. Missing
sources require no gates. -/
theorem circuit_eq_templates {n inputs outputs : ℕ} (L : Layout n inputs outputs) :
    circuit L = (List.finRange outputs).flatMap (fun j =>
      match L.route j with
      | none => []
      | some i => Steane.embedCircuit (pairEmbedding (L.input i) (L.output j) (L.disjoint i j)) copyTemplate) := by
  simp only [circuit, singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]
  induction (List.finRange outputs) with
  | nil => rfl
  | cons j js ih =>
    simp only [copyWord, copyTemplate_embed] at ih ⊢
    cases h : L.route j <;> simp [h, ih]

/-- Gather acts coherently on arbitrary complex amplitudes and is its own inverse. -/
theorem run_circuit {n inputs outputs : ℕ} (L : Layout n inputs outputs) (ψ : QState n) (x : Qubits n) :
    runLayered (circuit L) ψ x = ψ (gatherBasis L x) := by
  rw [circuit, singletonLayers_run]
  exact run_copyWord L _ (List.nodup_finRange _) ψ x

theorem circuit_valid {n inputs outputs : ℕ} (L : Layout n inputs outputs) :
    ∀ layer ∈ circuit L, LayerOk layer := singletonLayers_layerOk _

theorem circuit_numInstr_le {n inputs outputs : ℕ} (L : Layout n inputs outputs) : numInstr (circuit L) ≤ outputs := by
  rw [circuit, singletonLayers_numInstr]
  simpa only [copyWord, numInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.length_finRange] using List.length_filterMap_le _ (List.finRange outputs)

end QSampVerif.NativeWireGather
