import Theorems.Lem_QSampVerif_NativeSourceScheduledClean
import Theorems.Lem_QSampVerif_NativeRuntimeReplySlices

set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open MarkedReplyPorts MarkedRuntimeAttempt Turing BoundedStackExecution E261Clock
open NativeFixedTranscript

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The actual scheduled original reply reads its precomputed message.
Its loader scratch and raw report bank are blank at the moment it runs. -/
theorem scheduledBeforeReply_ready {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (i : Fin rounds) (b : Bool) (message : Qubits (width original rounds modes.length bits) → Str) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let ports := scheduledPorts (time := time) P base M hWidth i b
    let tapeOf (x : Qubits area) := x ∘ arenaTail P.n rounds extra ∘ ports.tape
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    (∀ x, runLayered prepass (zeroState area) x ≠ 0 → ∀ j,
      tapeOf x (ports.bank.input j) = (padEnc (message (x ∘ place))).getD j.val false) →
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire)) (anchor : Fin rounds → Fin 9),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let φ := prefixState A prepass i.val
    ∀ x : Qubits area, (if b then (A i).beforeSecond i φ else φ) x ≠ 0 →
      (∀ j, tapeOf x (ports.bank.input j) = (padEnc (message (x ∘ place))).getD j.val false) ∧
      (∀ j, tapeOf x (ports.bank.scratch j) = false) ∧
      ∀ j, x (arenaTail P.n rounds extra (ports.report j)) = false := by
  intro K base W reserved extra area baseWire work place ports tapeOf prepass hLoaded formats anchor A φ
  classical
  let s := markedOriginalStep P (2*i.val+b.toNat)
  let slot := scheduledProgramSlot P base W i b
  let localTape := coreWire (W+(s.inW.length+4)) s.outW.length
  let localReport := packetWire (W+(s.inW.length+4)) s.outW.length
  let valid (p : Qubits (width original rounds K bits) × Qubits (programSlotWidth s W)) : Prop :=
    (∀ j, p.2 (localTape (ports.bank.input j)) = (padEnc (message p.1)).getD j.val false) ∧
    (∀ j, p.2 (localTape (ports.bank.scratch j)) = false) ∧ (∀ j, p.2 (localReport j) = false)
  have hAuxBlank (u : Fin (programSlotWidth s W)) (hu : W ≤ u.val)
      (x : Qubits area) (hx : runLayered prepass (zeroState area) x ≠ 0) :
      x (arenaTail P.n rounds extra (slot u)) = false := by
    have hInit : arenaTail P.n rounds extra (slot u) ∉ Set.range place := by
      rintro ⟨k,hk⟩
      have he := congrArg Fin.val ((arenaTail P.n rounds extra).injective hk)
      change (initialInBase original rounds K bits diagnosis continuation policy k).val = (slot u).val at he
      have hLow := scheduledProgramSlot_afterPrefix P base W i b u
      have hHigh := (initialInBase original rounds K bits diagnosis continuation policy k).isLt
      change base ≤ (slot u).val at hLow
      change (initialInBase original rounds K bits diagnosis continuation policy k).val < base at hHigh
      omega
    by_contra hn
    exact hx (scheduledCircuit_blank P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth _ hInit
      (scheduledSlot_afterWork_off_workspace (time := time) P rounds base M hWidth i b u hu) x (Bool.eq_true_of_not_eq_false hn))
  have hInit (x : Qubits area) (hx : runLayered prepass (zeroState area) x ≠ 0) :
      valid (x ∘ place, x ∘ slot.trans (arenaTail P.n rounds extra)) := by
    refine ⟨hLoaded x hx,fun j => ?_,fun j => ?_⟩
    · apply hAuxBlank (localTape (packetWire W (s.inW.length+4) j)) _ x hx
      change W ≤ W+j.val
      omega
    · apply hAuxBlank (localReport j) _ x hx
      change W ≤ W+(s.inW.length+4)+j.val
      omega
  exact scheduledBeforeReply_slotBase_support (time := time) P base M hWidth i b work
    (initialInBase original rounds K bits diagnosis continuation policy)
    (initialInBase_off_formatInBase original rounds K bits diagnosis continuation policy) id id valid formats anchor prepass hInit

/-- Both literal scheduled replies have the original projected response
amplitude on each ambient history, with all workspace assigned as read. -/
theorem scheduledBeforeReply_fiber {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (i : Fin rounds) (b : Bool) (message : Qubits (width original rounds modes.length bits) → Str) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let step := markedOriginalStep P (2*i.val+b.toNat)
    let ports := scheduledPorts (time := time) P base M hWidth i b
    let tapeOf (x : Qubits area) := x ∘ arenaTail P.n rounds extra ∘ ports.tape
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    (∀ x, runLayered prepass (zeroState area) x ≠ 0 → ∀ j,
      tapeOf x (ports.bank.input j) = (padEnc (message (x ∘ place))).getD j.val false) →
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire)) (anchor : Fin rounds → Fin 9),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let φ := prefixState A prepass i.val
    let ψ := if b then (A i).beforeSecond i φ else φ
    ∀ x : Qubits area,
    let baseFiber : QState P.n := fun v => ψ (Steane.replaceBits (ports.placement rounds) x
      (runtimeReplyBasis v (tapeOf x) (fun _ : Fin step.outW.length => false)))
    runLayered (ports.circuit rounds) ψ x = response (some step) (message (x ∘ place)) baseFiber
      (x ∘ arenaTail P.n rounds extra ∘ ports.report) (x ∘ arenaCore P.n rounds extra) := by
  intro K base W reserved extra area baseWire work place step ports tapeOf prepass hLoaded formats anchor A φ ψ x baseFiber
  apply ports.circuit_prepared_fiber rounds (message (x ∘ place)) ψ x
  intro y q hq
  have hPlace : q ∘ place = x ∘ place := by
    funext j
    apply Steane.replaceBits_outside
    exact scheduledPorts_off_formatterBase (time := time) P base M hWidth i b
      (initialInBase original rounds K bits diagnosis continuation policy j)
  obtain ⟨hInput,hScratch,hReport⟩ := scheduledBeforeReply_ready P original rounds bits diagnosis continuation policy
    C₀ d κ L modes M hWidth i b message hLoaded formats anchor q hq
  rw [hPlace] at hInput
  exact ⟨hInput,hScratch,funext hReport⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
