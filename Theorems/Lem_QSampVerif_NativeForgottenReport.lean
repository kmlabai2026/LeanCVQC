import Theorems.Lem_QSampVerif_NativeWireGather

set_option autoImplicit false

namespace QSampVerif.NativeForgottenReport

open QAlgorithms QAlgorithms.Complexity

def dataWire (n w : ℕ) : Fin n ↪ Fin (n + w) := Fin.castAddEmb w

def reportWire (n w : ℕ) : Fin w ↪ Fin (n + w) := Fin.natAddEmb n

private theorem disjointWires (n w : ℕ) (i : Fin n) (j : Fin w) :
    dataWire n w i ≠ reportWire n w j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = n + j.val at hv
  have := i.isLt
  omega

private def copyLayout {n : ℕ} (out : List (Fin n)) :
    NativeWireGather.Layout (n + out.length) n out.length where
  input := dataWire n out.length
  output := reportWire n out.length
  disjoint := disjointWires n out.length
  route := fun i => some (out.get i)

/-- Coherently record the measured bits on fresh wires. The later circuit
will leave these wires alone, so ignoring them implements outcome forgetting. -/
def copyReport {n : ℕ} (out : List (Fin n)) : Layered (n + out.length) :=
  NativeWireGather.circuit (copyLayout out)

theorem copyReport_gate_count {n : ℕ} (out : List (Fin n)) : numInstr (copyReport out) ≤ out.length :=
  NativeWireGather.circuit_numInstr_le _

def freshReport {n : ℕ} (out : List (Fin n)) (ψ : QState n) : QState (n + out.length) :=
  fun x => if ∀ i : Fin out.length, x (reportWire n out.length i) = false then
    ψ (x ∘ dataWire n out.length) else 0

private theorem copyReport_run {n : ℕ} (out : List (Fin n)) (ψ : QState n) (x : Qubits (n + out.length)) :
    runLayered (copyReport out) (freshReport out ψ) x =
      project out (x ∘ reportWire n out.length) ψ (x ∘ dataWire n out.length) := by
  let L := copyLayout out
  rw [copyReport, NativeWireGather.run_circuit]
  have hData : NativeWireGather.gatherBasis L x ∘ dataWire n out.length = x ∘ dataWire n out.length := by
    funext i
    exact NativeWireGather.gatherBasis_input L x i
  have hRecord (j : Fin out.length) :
      NativeWireGather.gatherBasis L x (reportWire n out.length j) =
        xor (x (reportWire n out.length j)) (x (dataWire n out.length (out.get j))) :=
    NativeWireGather.gatherBasis_output L x j
  change (if ∀ j : Fin out.length, NativeWireGather.gatherBasis L x (reportWire n out.length j) = false then
      ψ (NativeWireGather.gatherBasis L x ∘ dataWire n out.length) else 0) =
    (if ∀ j : Fin out.length, x (dataWire n out.length (out.get j)) = x (reportWire n out.length j) then
      ψ (x ∘ dataWire n out.length) else 0)
  have eq (a b : Bool) : xor a b = false ↔ b = a := by cases a <;> cases b <;> decide
  simp only [hData, hRecord, eq]

/-- Coherent copy followed by a circuit on the original data wires. -/
def runWithForgottenReport {n : ℕ} (out : List (Fin n)) (c : Layered n) : Layered (n + out.length) :=
  copyReport out ++ Steane.embedCircuit (dataWire n out.length) c

theorem runWithForgottenReport_fiber {n : ℕ} (out : List (Fin n)) (c : Layered n) (ψ : QState n)
    (x : Qubits (n + out.length)) :
    runLayered (runWithForgottenReport out c) (freshReport out ψ) x =
      runLayered c (project out (x ∘ reportWire n out.length) ψ) (x ∘ dataWire n out.length) := by
  have hAppend (u v : Layered (n + out.length)) (φ : QState (n + out.length)) :
      runLayered (u ++ v) φ = runLayered v (runLayered u φ) := List.foldl_append
  rw [runWithForgottenReport, hAppend, Steane.runEmbedded_apply]
  congr 2
  funext y
  rw [copyReport_run]
  have hData : Steane.replaceBits (dataWire n out.length) x y ∘ dataWire n out.length = y := by
    funext i
    exact Steane.replaceBits_inside _ _ _ _
  have hReport :
      Steane.replaceBits (dataWire n out.length) x y ∘ reportWire n out.length =
        x ∘ reportWire n out.length := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, h⟩ => disjointWires n out.length i j h)
  rw [hData, hReport]

private def splitDataReport (n w : ℕ) : Qubits (n + w) ≃ Qubits n × Qubits w :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

private theorem splitDataReport_apply (n w : ℕ) (x : Qubits (n + w)) :
    splitDataReport n w x = (x ∘ dataWire n w, x ∘ reportWire n w) := rfl

/-- Summing the copied report wires reproduces exactly the sum of Born masses
of the projected input states. The final event inspects only the native data. -/
theorem runWithForgottenReport_event {n : ℕ} (out : List (Fin n)) (c : Layered n) (ψ : QState n)
    (event : Qubits n → Bool) :
    (∑ x : Qubits (n + out.length), if event (x ∘ dataWire n out.length) then
      ‖runLayered (runWithForgottenReport out c) (freshReport out ψ) x‖ ^ 2 else 0) =
    ∑ a : Qubits out.length, ∑ y : Qubits n, if event y then
      ‖runLayered c (project out a ψ) y‖ ^ 2 else 0 := by
  simp only [runWithForgottenReport_fiber]
  rw [Fintype.sum_equiv (splitDataReport n out.length) _
    (fun z => if event z.1 then ‖runLayered c (project out z.2 ψ) z.1‖ ^ 2 else 0)
    (by intro x; rw [splitDataReport_apply])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

end QSampVerif.NativeForgottenReport
