import Theorems.Lem_QSampVerif_NativeProgramEncoding
import Theorems.Lem_QSampVerif_NativeClassicalFiber

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeProgramEncoding

variable {m n gates reports : ℕ}

private abbrev gateBits (n gates : ℕ) := gates * NativeProgramCode.recordWidth n
private abbrev addressBits (n reports : ℕ) := reports * n

/-- The compiler's ordered output bits feed two disjoint native program banks.
The source bank occupies wires outside the two interpreters. -/
structure Loader (m n gates reports : ℕ) where
  eval : Layout m n gates reports
  source : Fin (gateBits n gates + addressBits n reports) ↪ Fin m
  sourceOffGate : ∀ i j, source i ≠ eval.program j
  sourceOffReadout : ∀ i j, source i ≠ eval.readout j

private def gateLoad (L : Loader m n gates reports) :
    NativeWireGather.Layout m (gateBits n gates + addressBits n reports) (gateBits n gates) where
  input := L.source
  output := gateProgramWires L.eval
  route i := some (Fin.castAdd (addressBits n reports) i)
  disjoint i _ := L.sourceOffGate i _

private def addressLoad (L : Loader m n gates reports) :
    NativeWireGather.Layout m (gateBits n gates + addressBits n reports) (addressBits n reports) where
  input := L.source
  output := readoutProgramWires L.eval
  route i := some (Fin.natAdd (gateBits n gates) i)
  disjoint i _ := L.sourceOffReadout i _

private theorem programBanks_disjoint (L : Loader m n gates reports) (i : Fin (gateBits n gates))
    (j : Fin (addressBits n reports)) :
    gateProgramWires L.eval i ≠ readoutProgramWires L.eval j := by
  intro h
  obtain ⟨k, hGate, _⟩ := L.eval.disjointBanks _ _ h
  have he := congrArg Fin.val hGate
  change n + (finProdFinEquiv.symm i).1.val * NativeProgramCode.recordWidth n + (finProdFinEquiv.symm i).2.val =
    k.val at he
  have hk := k.isLt
  omega

/-- Native CNOTs transfer the ordered output of the classical circuit into
the gate and readout-address banks. -/
def Loader.circuit (L : Loader m n gates reports) : Layered m :=
  NativeWireGather.circuit (gateLoad L) ++ NativeWireGather.circuit (addressLoad L)

noncomputable def Loader.loaded (L : Loader m n gates reports) (x : Qubits m) : Qubits m :=
  NativeWireGather.gatherBasis (addressLoad L) (NativeWireGather.gatherBasis (gateLoad L) x)

/-- On any complex amplitudes, the transfer applies the two reversible wire gathers. -/
theorem Loader.run (L : Loader m n gates reports) (ψ : QState m) (x : Qubits m) :
    runLayered L.circuit ψ x = ψ (NativeWireGather.gatherBasis (gateLoad L)
      (NativeWireGather.gatherBasis (addressLoad L) x)) := by
  rw [Loader.circuit, show ∀ (a b : Layered m), runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) from
    fun _ _ => List.foldl_append .., NativeWireGather.run_circuit, NativeWireGather.run_circuit]

/-- The basis assignment before the transfer, for any assignment afterward. -/
noncomputable def Loader.before (L : Loader m n gates reports) (x : Qubits m) : Qubits m :=
  NativeWireGather.gatherBasis (gateLoad L) (NativeWireGather.gatherBasis (addressLoad L) x)

theorem Loader.run_before (L : Loader m n gates reports) (ψ : QState m) (x : Qubits m) :
    runLayered L.circuit ψ x = ψ (L.before x) := L.run ψ x

theorem Loader.loaded_before (L : Loader m n gates reports) (x : Qubits m) :
    L.loaded (L.before x) = x := by
  unfold Loader.loaded Loader.before
  rw [NativeWireGather.gatherBasis_involution, NativeWireGather.gatherBasis_involution]

theorem Loader.run_basis (L : Loader m n gates reports) (x : Qubits m) :
    runLayered L.circuit (basisAmplitudes x) = basisAmplitudes (L.loaded x) := by
  rw [Loader.circuit, show ∀ (a b : Layered m),
    runLayered (a ++ b) (basisAmplitudes x) = runLayered b (runLayered a (basisAmplitudes x)) from
    fun _ _ => List.foldl_append .., NativeWireGather.run_basis, NativeWireGather.run_basis]
  rfl

theorem Loader.outside (L : Loader m n gates reports) (x : Qubits m) (j : Fin m)
    (hg : ¬∃ i, gateProgramWires L.eval i = j)
    (hr : ¬∃ i, readoutProgramWires L.eval i = j) :
    L.loaded x j = x j := by
  unfold Loader.loaded
  rw [NativeWireGather.gatherBasis_outside _ _ _ hr, NativeWireGather.gatherBasis_outside _ _ _ hg]

/-- The classical source bits remain available after transferring them. -/
theorem Loader.source_unchanged (L : Loader m n gates reports) (x : Qubits m)
    (i : Fin (gateBits n gates + addressBits n reports)) : L.loaded x (L.source i) = x (L.source i) := by
  unfold Loader.loaded
  exact (NativeWireGather.gatherBasis_input (addressLoad L) _ i).trans
    (NativeWireGather.gatherBasis_input (gateLoad L) _ i)

/-- Initialized instruction registers receive exactly the emitted opcode and
operand record bits, in their prescribed order. -/
theorem Loader.gateBits_loaded (L : Loader m n gates reports) (x : Qubits m)
    (hZero : ∀ i, x (gateProgramWires L.eval i) = false) (i : Fin (gateBits n gates)) :
    L.loaded x (gateProgramWires L.eval i) = x (L.source (Fin.castAdd (addressBits n reports) i)) := by
  unfold Loader.loaded
  have hd : ¬∃ j, (addressLoad L).output j = gateProgramWires L.eval i :=
    fun ⟨j, h⟩ => programBanks_disjoint L i j h.symm
  rw [NativeWireGather.gatherBasis_outside _ _ _ hd]
  change NativeWireGather.gatherBasis (gateLoad L) x ((gateLoad L).output i) = _
  rw [NativeWireGather.gatherBasis_output]
  exact show xor (x (gateProgramWires L.eval i)) (x (L.source (Fin.castAdd (addressBits n reports) i))) = _ by
    rw [hZero, Bool.false_xor]

/-- Initialized address registers receive exactly the emitted output-wire code. -/
theorem Loader.addressBits_loaded (L : Loader m n gates reports) (x : Qubits m)
    (hZero : ∀ i, x (readoutProgramWires L.eval i) = false) (i : Fin (addressBits n reports)) :
    L.loaded x (readoutProgramWires L.eval i) = x (L.source (Fin.natAdd (gateBits n gates) i)) := by
  let y := NativeWireGather.gatherBasis (gateLoad L) x
  have hd : ¬∃ j, (gateLoad L).output j = readoutProgramWires L.eval i :=
    fun ⟨j, h⟩ => programBanks_disjoint L j i h
  have hs : y (L.source (Fin.natAdd (gateBits n gates) i)) = x (L.source (Fin.natAdd (gateBits n gates) i)) :=
    NativeWireGather.gatherBasis_input (gateLoad L) x _
  have hz : y (readoutProgramWires L.eval i) = false :=
    (NativeWireGather.gatherBasis_outside (gateLoad L) x _ hd).trans (hZero i)
  change NativeWireGather.gatherBasis (addressLoad L) y ((addressLoad L).output i) = _
  rw [NativeWireGather.gatherBasis_output]
  change xor (y (readoutProgramWires L.eval i)) (y (L.source (Fin.natAdd (gateBits n gates) i))) = _
  rw [hz, Bool.false_xor, hs]

/-- The fixed transfer installs the program invariants checked by the native
Eval circuit from the compiler's two ordered payloads. -/
theorem Loader.installs (L : Loader m n gates reports) (E : EvalCircuit) (fits : E.N ≤ n) (x : Qubits m)
    (hGateZero : ∀ i, x (gateProgramWires L.eval i) = false)
    (hReadoutZero : ∀ i, x (readoutProgramWires L.eval i) = false)
    (hGate : ∀ i, x (L.source (Fin.castAdd (addressBits n reports) i)) =
      (gateProgram (evalWord E fits) gates).getD i.val false)
    (hReadout : ∀ i, x (L.source (Fin.natAdd (gateBits n gates) i)) =
      (readoutProgram (E.outW.map (Fin.castLEEmb fits)) reports).getD i.val false) :
    hasGateCode L.eval (evalWord E fits) (L.loaded x) ∧
      hasReadout L.eval (evalRoute reports E fits) (L.loaded x) :=
  ⟨hasGateCode_of_loaded _ _ _ (fun i => (L.gateBits_loaded x hGateZero i).trans (hGate i)),
    hasReadout_of_loaded _ _ _ _ (fun i => (L.addressBits_loaded x hReadoutZero i).trans (hReadout i))⟩

theorem Loader.circuit_valid (L : Loader m n gates reports) : ∀ layer ∈ L.circuit, LayerOk layer := by
  intro layer hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeWireGather.circuit_valid _ _ h
  · exact NativeWireGather.circuit_valid _ _ h

theorem Loader.circuit_numInstr_le (L : Loader m n gates reports) :
    numInstr L.circuit ≤ gateBits n gates + addressBits n reports := by
  have h (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [Loader.circuit, h]
  exact Nat.add_le_add (NativeWireGather.circuit_numInstr_le _) (NativeWireGather.circuit_numInstr_le _)

end QSampVerif.NativeEvalProgram
