import Theorems.Lem_QSampVerif_NativePhysicalTranscript
import Theorems.Lem_QSampVerif_NativeGroupedOr

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open NativePacket (coreWire packetWire withPacket withPacket_embed)

/-- A runtime-generated message can occupy any read-only bank. Its supplied
padding bits use the original prover input slot order. -/
structure MessageBank (slots tape : ℕ) where
  input : Fin slots ↪ Fin tape
  scratch : Fin (slots + 4) ↪ Fin tape
  apart : ∀ i j, input i ≠ scratch j

private theorem run_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append

private theorem numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private def responseLayout {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    NativeGroupedOr.Layout (n + tape) n s.inW.length :=
  NativeGroupedOr.packetLayout bank.input bank.scratch bank.apart

/-- Load the classically computed message from physical wires and apply the
unchanged prover step. Initialize the loader workspace before the first use. -/
def runtimeResponse {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    Layered (n + tape) :=
  NativeGroupedOr.circuit s.inW (responseLayout s bank) ++
    Steane.embedCircuit (coreWire n tape) (singletonLayers s.circ)

theorem runtimeResponse_run {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape)
    (msg : Str) (a : Qubits tape) (ψ : QState n)
    (hInput : ∀ i, a (bank.input i) = (padEnc msg).getD i.val false)
    (hScratch : ∀ j, a (bank.scratch j) = false) :
    runLayered (runtimeResponse s bank) (withPacket ψ a) =
      withPacket (runLayered s.circ (loadX s.inW (padEnc msg) ψ)) a := by
  rw [runtimeResponse, run_append, responseLayout,
    NativeGroupedOr.withPacket_run _ _ _ _ _ _ _ hInput hScratch,
    withPacket_embed, singletonLayers_run]

theorem runtimeResponse_valid {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    ∀ l ∈ runtimeResponse s bank, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeGroupedOr.circuit_valid s.inW (responseLayout s bank) _ h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (singletonLayers_layerOk s.circ) _ h

theorem runtimeResponse_numInstr_le {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    numInstr (runtimeResponse s bank) ≤
      s.inW.length * (3 + 35 * (126 * (s.inW.length + 1) + 92)) + numInstr s.circ := by
  simp only [runtimeResponse, numInstr_append, NativeRoutedLookup.embedCircuit_numInstr,
    singletonLayers_numInstr]
  exact Nat.add_le_add_right (NativeGroupedOr.circuit_numInstr_le s.inW (responseLayout s bank)) _

/-- Keep the runtime tape and the prover data while recording exactly the
original raw reply into fresh wires. -/
def runtimeRecord {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    Layered (n + tape + s.outW.length) :=
  Steane.embedCircuit (coreWire (n + tape) s.outW.length) (runtimeResponse s bank) ++
    copyReport (coreWire n tape) s.outW

/-- Every report fiber and every preserved tape coordinate agree with the
literal projected branch of the actual quantum prover response. -/
theorem runtimeRecord_fiber {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape)
    (msg : Str) (a : Qubits tape) (ψ : QState n)
    (hInput : ∀ i, a (bank.input i) = (padEnc msg).getD i.val false)
    (hScratch : ∀ j, a (bank.scratch j) = false) (x : Qubits (n + tape + s.outW.length)) :
    let report := x ∘ packetWire (n + tape) s.outW.length
    let core := x ∘ coreWire (n + tape) s.outW.length
    runLayered (runtimeRecord s bank) (withPacket (withPacket ψ a) (fun _ => false)) x =
      withPacket (response (some s) msg ψ report) a core := by
  dsimp only
  rw [runtimeRecord, run_append, withPacket_embed, runtimeResponse_run s bank msg a ψ hInput hScratch,
    copyReport_withPacket]
  let core := x ∘ coreWire (n + tape) s.outW.length
  let report := x ∘ packetWire (n + tape) s.outW.length
  let φ := runLayered s.circ (loadX s.inW (padEnc msg) ψ)
  by_cases hReport : ∀ j : Fin s.outW.length, core (coreWire n tape (s.outW.get j)) = report j
  · have h' : ∀ j : Fin s.outW.length, (core ∘ coreWire n tape) (s.outW.get j) = report j := hReport
    change (if ∀ j : Fin s.outW.length, core (coreWire n tape (s.outW.get j)) = report j
      then withPacket φ a core else 0) = withPacket (project s.outW report φ) a core
    simp only [NativePacket.withPacket, project, if_pos hReport, if_pos h']
  · have h' : ¬ ∀ j : Fin s.outW.length, (core ∘ coreWire n tape) (s.outW.get j) = report j := hReport
    change (if ∀ j : Fin s.outW.length, core (coreWire n tape (s.outW.get j)) = report j
      then withPacket φ a core else 0) = withPacket (project s.outW report φ) a core
    simp only [NativePacket.withPacket, project, if_neg hReport, if_neg h', ite_self]

theorem runtimeRecord_numInstr_le {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    numInstr (runtimeRecord s bank) ≤
      s.inW.length * (3 + 35 * (126 * (s.inW.length + 1) + 92)) + numInstr s.circ + s.outW.length := by
  simp only [runtimeRecord, numInstr_append, NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (runtimeResponse_numInstr_le s bank) (copyReport_numInstr_le _ _)

end QSampVerif.NativeFixedTranscript
