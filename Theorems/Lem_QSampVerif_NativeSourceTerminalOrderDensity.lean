import Theorems.Lem_QSampVerif_NativeSourceTerminalOrder
import Theorems.Lem_QSampVerif_NativeSourceTerminalDensity

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

/-- The copied terminal effect is needed only on the protected records
produced by the original raw paths. -/
theorem nativeSourceOrderedCalls_copiedTerminal_density_onPaths {m tape p r : ℕ} {Log : Type*}
    (N : ℕ) (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ i, Fin (width i) ↪ Fin tape)
    (hChart : ∀ i, (T i).input.trans (chart (i.val+1)) = chart i.val)
    (read : ℕ → Qubits tape → Log) (write : ∀ i, Log → (T i).Report → Log)
    (hRead : ∀ i a r, read (i.val+1) (Steane.replaceBits (slot i) a ((T i).record r)) = write i (read i.val a) r)
    (a : Qubits tape) (ψ : QState (live 0)) (core : Fin r ↪ Fin (live N))
    (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (accept : Qubits p → Bool)
    (E : Log → Matrix (Qubits r) (Qubits r) ℂ)
    (finish : (Log →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ)
    (hFinish : ∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) :
    let late (i : ℕ) := (chart i).trans (coreWire m p)
    let ss := List.ofFn fun i => (T i).placed (late (i.val+1)) (slot i)
    let source := core.trans (chart N)
    let emb := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
      (nativeSourceTerminalOrder m tape p).toEmbedding
    let tail := nativeSourceOrderedCopiedTerminal source place W
    let θ := Steane.onRegister (late 0) ψ
    (∀ (path : NativeSourceRecordedStage.Path ss) (φ : QState r),
      let record := (NativeSourceRecordedStage.outputs ss path a θ).1
      (∑ y : Qubits p, if accept y then ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) =
        (quad (E (read N record)) φ).re) →
    NativeSourceRecordedStage.terminalEvent ss a θ tail (fun x => accept (x ∘ emb)) = finish (
      dependentChronologicalApply (fun k => Log →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
        (Finsupp.single (read 0 a) (Matrix.vecMulVec ψ (star ψ))) N (fun i => (T i).publicDensityStep (write i))) := by
  intro late ss source emb tail θ hEffect
  have hLater (i : Fin N) : (T i).input.trans (late (i.val+1)) = late i.val := by
    apply Function.Embedding.ext
    intro j
    exact congrArg (fun e : Fin (live i.val) ↪ Fin m => coreWire m p (e j)) (hChart i)
  apply nativeSourceOrderedCalls_terminal_density N live width T late slot hLater read write hRead a ψ
    tail (fun x => accept (x ∘ emb)) finish
  intro path out φ
  obtain ⟨χ,hχ⟩ := nativeSourceOrderedCalls_final_chart live width T late slot a ψ path
  change out.2 = Steane.onRegister (late N) χ at hχ
  have hEmbed : out.2 = Steane.onRegister (coreWire m p) (Steane.onRegister (chart N) χ) := by
    rw [hχ,← Steane.onRegister_comp]
  have hReadState : φ = χ := by
    funext x
    change out.2 (Steane.replaceBits (late N) (fun _ => false) x) = χ x
    rw [hχ]
    have hBlank : Steane.outsideZero (late N) (Steane.replaceBits (late N) (fun _ => false) x) :=
      fun j hj => Steane.replaceBits_outside _ _ _ j hj
    rw [Steane.onRegister,if_pos hBlank]
    exact congrArg χ (funext (Steane.replaceBits_inside (late N) (fun _ => false) x))
  rw [hEmbed,hReadState,hFinish]
  exact (nativeSourceOrderedCopiedTerminal_event_eq_effect source place W accept out.1 (Steane.onRegister (chart N) χ)
    (E (read N out.1)) (hEffect path)).trans
    (congrArg (fun R => (E (read N out.1)*R).trace.re) (nativeSourceOrderedFinalChart_marginal core (chart N) χ))

/-- Apply the same terminal circuit to every raw path of the original
ordered chronology. The native effect reads only the actual retained
label record and the marginal of the original prover wires. -/
theorem nativeSourceOrderedCalls_copiedTerminal_density {m tape p r : ℕ} {Log : Type*}
    (N : ℕ) (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ i, Fin (width i) ↪ Fin tape)
    (hChart : ∀ i, (T i).input.trans (chart (i.val+1)) = chart i.val)
    (read : ℕ → Qubits tape → Log) (write : ∀ i, Log → (T i).Report → Log)
    (hRead : ∀ i a r, read (i.val+1) (Steane.replaceBits (slot i) a ((T i).record r)) = write i (read i.val a) r)
    (a : Qubits tape) (ψ : QState (live 0)) (core : Fin r ↪ Fin (live N))
    (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (accept : Qubits p → Bool)
    (E : Log → Matrix (Qubits r) (Qubits r) ℂ)
    (finish : (Log →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ)
    (hFinish : ∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re)
    (hEffect : ∀ (record : Qubits tape) (φ : QState r), (∑ y : Qubits p, if accept y then
      ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) = (quad (E (read N record)) φ).re) :
    let late (i : ℕ) := (chart i).trans (coreWire m p)
    let ss := List.ofFn fun i => (T i).placed (late (i.val+1)) (slot i)
    let source := core.trans (chart N)
    let emb := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
      (nativeSourceTerminalOrder m tape p).toEmbedding
    let tail := nativeSourceOrderedCopiedTerminal source place W
    let θ := Steane.onRegister (late 0) ψ
    NativeSourceRecordedStage.terminalEvent ss a θ tail (fun x => accept (x ∘ emb)) = finish (
      dependentChronologicalApply (fun k => Log →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
        (Finsupp.single (read 0 a) (Matrix.vecMulVec ψ (star ψ))) N (fun i => (T i).publicDensityStep (write i))) :=
  nativeSourceOrderedCalls_copiedTerminal_density_onPaths N live width T chart slot hChart read write hRead
    a ψ core place W accept E finish hFinish (fun _ φ => hEffect _ φ)

end QSampVerif.HNTest.NativeLabel
