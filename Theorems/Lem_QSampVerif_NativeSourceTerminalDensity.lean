import Theorems.Lem_QSampVerif_NativeSourceFixedCutOrderedEvent
import Theorems.Lem_QSampVerif_NativeSourceOrderedDensity

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

/-- Evaluate the actual continuation on the exact native label
density of a closed, fully guarded raw tape program. -/
theorem NativeSourceRecordedStage.terminalEvent_eq_density {m tape n : ℕ} {Log : Type*}
    (ss : List (NativeSourceRecordedStage m tape)) (a : Qubits tape) (ψ : QState m)
    (read : Qubits tape → Log) (chart : Fin n ↪ Fin m)
    (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool)
    (finish : (Log →₀ Matrix (Qubits n) (Qubits n) ℂ) →ₗ[ℝ] ℝ)
    (hTerminal : ∀ path : NativeSourceRecordedStage.Path ss,
      let out := NativeSourceRecordedStage.outputs ss path a ψ
      let φ (q : Qubits n) := out.2 (Steane.replaceBits chart (fun _ => false) q)
      (∑ x, if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0) =
        finish (Finsupp.single (read out.1) (Matrix.vecMulVec φ (star φ)))) :
    let paths := NativeSourceRecordedStage.ketHistoryFold ss (Finsupp.single (a,ψ) 1)
    NativeSourceRecordedStage.terminalEvent ss a ψ W accept =
      finish (nativeRecordedKetDensity n (nativeSourceTapeHistoryDecode read chart paths)) := by
  intro paths
  dsimp only [paths]
  rw [NativeSourceRecordedStage.terminalEvent,NativeSourceRecordedStage.ketHistoryFold_single]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro path _
  rw [nativeSourceTapeHistoryDecode,Finsupp.linearCombination_single,one_smul,
    nativeRecordedKetDensity,Finsupp.linearCombination_single,one_smul]
  exact hTerminal path

/-- The ordered tape accepts with the public density obtained by
composing the exact local physical calls before the terminal effect. -/
theorem nativeSourceOrderedCalls_terminal_density {m tape : ℕ} {Log : Type*}
    (N : ℕ) (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (dst : ∀ i, Fin (width i) ↪ Fin tape)
    (hChart : ∀ i, (T i).input.trans (chart (i.val+1)) = chart i.val)
    (read : ℕ → Qubits tape → Log) (write : ∀ i, Log → (T i).Report → Log)
    (hRead : ∀ i a r, read (i.val+1) (((T i).placed (chart (i.val+1)) (dst i)).next a r) = write i (read i.val a) r)
    (a : Qubits tape) (ψ : QState (live 0))
    (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool)
    (finish : (Log →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ) :
    let ss := List.ofFn fun i => (T i).placed (chart (i.val+1)) (dst i)
    let θ := Steane.onRegister (chart 0) ψ
    (∀ path : NativeSourceRecordedStage.Path ss,
      let out := NativeSourceRecordedStage.outputs ss path a θ
      let φ (q : Qubits (live N)) := out.2 (Steane.replaceBits (chart N) (fun _ => false) q)
      (∑ x, if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0) =
        finish (Finsupp.single (read N out.1) (Matrix.vecMulVec φ (star φ)))) →
    NativeSourceRecordedStage.terminalEvent ss a θ W accept = finish (
      dependentChronologicalApply (fun k => Log →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
        (Finsupp.single (read 0 a) (Matrix.vecMulVec ψ (star ψ))) N (fun i => (T i).publicDensityStep (write i))) := by
  intro ss θ hTerminal
  have hEnd := NativeSourceRecordedStage.terminalEvent_eq_density ss a θ (read N) (chart N) W accept finish hTerminal
  have hChron := nativeSourceOrderedCalls_decodedDensity N live width T chart dst hChart read write hRead a ψ
  exact hEnd.trans (congrArg finish hChron)

end QSampVerif.HNTest.NativeLabel
