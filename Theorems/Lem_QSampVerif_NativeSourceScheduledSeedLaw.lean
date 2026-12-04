import Theorems.Lem_QSampVerif_NativeSourceScheduledPrepass
import Theorems.Lem_QSampVerif_NativeArenaFairHistory
import Theorems.Lem_QSampVerif_NativeProtectedHistory

set_option autoImplicit false
set_option maxRecDepth 8100
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts SourceMarkNativeTicket
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Loading the original public messages leaves the joint law of all
initial private coins and decoded mark tickets unchanged. -/
theorem scheduledCircuit_seedEvent {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (event : Qubits (width original rounds modes.length bits) → Bool) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let ψ := runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth)
      (zeroState area)
    (∑ y, if event (y ∘ place) then ‖ψ y‖^2 else 0) = ∑ x, if event x then
      ‖runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits)) x‖^2 else 0 := by
  intro K base reserved area place ψ
  let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  let loader := programListCircuit M cap time layout words
  let init := runLayered (placedCircuit P.n original rounds K bits diagnosis continuation policy reserved d) (zeroState area)
  have hRun : ψ = runLayered loader init := List.foldl_append ..
  have hOff (l : List (Instr area)) (hl : l ∈ loader) (g : Instr area) (hg : g ∈ l) (j : Fin area)
      (hj : historyMixingWire g = some j) (u : Fin (width original rounds K bits)) : place u ≠ j := by
    obtain ⟨v,hv⟩ := programListCircuit_target_mem M cap time layout words hl hg hj
    intro he
    exact layout.disjoint (initialInBase original rounds K bits diagnosis continuation policy u) v (he.trans hv.symm)
  rw [hRun]
  calc
    _ = ∑ y, if event (y ∘ place) then ‖init y‖^2 else 0 :=
      runLayered_preserves_readout_mass place event true loader hOff init
    _ = _ := by
      rw [show init = _ from placedCircuit_run P.n original rounds K bits diagnosis continuation policy reserved d]
      exact onRegister_event place _ event

/-- The exact original consumed coin blocks and the independently
rounded mark and family entries have their intended joint law. -/
theorem scheduledCircuit_seedTape_mass {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length) (s : Qubits (protectedWidth original rounds bits)) (target : Fin modes.length → Bool × Option SourceDefectFamily) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let A := tapeLayout original rounds K bits
    let ψ := runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth)
      (zeroState area)
    (∑ y, if decide ((y ∘ place) ∘ protectedCoins original rounds K bits = s ∧
        ∀ i, ((A.read (y ∘ place)).marks i,(A.read (y ∘ place)).families i) = target i) then ‖ψ y‖^2 else 0) =
      (2^protectedWidth original rounds bits : ℝ)⁻¹ * ∏ i,
        FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false (target i).1 *
          ((sourceDefectFamilyTicketCount (2^bits) (target i).2 : ℝ)/(2^bits : ℕ)) := by
  intro K base reserved area place A ψ
  let event (x : Qubits (width original rounds K bits)) := decide (x ∘ protectedCoins original rounds K bits = s ∧
    ∀ i, ((A.read x).marks i,(A.read x).families i) = target i)
  exact (scheduledCircuit_seedEvent P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth event).trans
    (circuit_mass original rounds K bits d hd s target)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
