import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterEvent
import Theorems.Lem_QSampVerif_NativeProtectedHistory

set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

private theorem blank_embed {m k : ℕ} (e : Fin k ↪ Fin m) (C : Layered k) (j : Fin m) (hj : j ∉ Set.range e)
    (ψ : QState m) (hBlank : ∀ x, x j = true → ψ x = 0) :
    ∀ x, x j = true → runLayered (Steane.embedCircuit e C) ψ x = 0 := by
  intro x hx
  rw [Steane.runEmbedded_apply]
  have hPoint (y : Qubits k) : ψ (Steane.replaceBits e x y) = 0 := by
    apply hBlank
    rw [Steane.replaceBits_outside _ _ _ _ hj, hx]
  rw [funext hPoint, Steane.runLayered_zero]

private theorem blank_targets {m : ℕ} (C : Layered m) (j : Fin m)
    (hOff : ∀ l ∈ C, ∀ g ∈ l, historyMixingWire g ≠ some j) (ψ : QState m)
    (hBlank : ∀ x, x j = true → ψ x = 0) : ∀ x, x j = true → runLayered C ψ x = 0 := by
  have hKeep (l : List (Instr m)) (hl : l ∈ C) (g : Instr m) (hg : g ∈ l) (u : Fin m)
      (hu : historyMixingWire g = some u) (x : Qubits m) (b : Bool) : (Function.update x u b) j = x j := by
    apply Function.update_of_ne
    intro he
    subst u
    exact hOff l hl g hg hu
  have hZero : markedHistoryFiber (fun x => x j) true ψ = fun _ => 0 := by
    funext x
    by_cases hx : x j = true <;> simp [markedHistoryFiber, hx, hBlank]
  have hKeep' := runLayered_historyFiber (fun x => x j) true C hKeep ψ
  rw [hZero, Steane.runLayered_zero] at hKeep'
  intro x hx
  have h := congrFun hKeep' x
  simpa only [markedHistoryFiber, hx, if_true] using h

private theorem laterAux_off_core {n N extra : ℕ} (future : Fin N) (w : Fin (width n))
    (hw : w ∉ Set.range (proverCore n)) : attemptPlacement n N extra future w ∉ Set.range (arenaCore n N extra) := by
  rintro ⟨j, h⟩
  rw [← attemptPlacement_core n N extra future j] at h
  exact hw ⟨j, (attemptPlacement n N extra future).injective h⟩

private theorem laterAux_off_tail {n N extra : ℕ} (future : Fin N) (w : Fin (width n)) :
    attemptPlacement n N extra future w ∉ Set.range (arenaTail n N extra) := by
  rintro ⟨j, h⟩
  exact arenaTail_off_attempt n N extra future j ⟨w, h.symm⟩

private theorem laterAux_off_reply {n N extra : ℕ} {s : RoundStep n} (B : MarkedReplyPorts s extra)
    (future : Fin N) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) :
    attemptPlacement n N extra future w ∉ Set.range (B.placement N) := by
  rintro ⟨j, h⟩
  have hPlace := B.placement_mem_core_or_tail N j
  rw [h] at hPlace
  exact hPlace.elim (laterAux_off_core future w hw) (laterAux_off_tail future w)

/-- The original reply operations and all preceding marked extraction
circuits preserve every unused chart coordinate of the next attempt. The
independent formatting stage only needs to avoid that attempt's fresh bank. -/
theorem MarkedRuntimeAttempt.prefixState_blank_aux {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (future : Fin N) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n))
    (hPrepass : ∀ x, x (attemptPlacement n N extra future w) = true →
      runLayered prepass (zeroState (arenaWidth n N extra)) x = 0)
    (hFormat : ∀ i : Fin N, i.val < future.val → ∀ l ∈ (A i).formatRecord, ∀ g ∈ l,
      historyMixingWire g ≠ some (attemptPlacement n N extra future w))
    (i : ℕ) (hi : i ≤ future.val) :
    ∀ x, x (attemptPlacement n N extra future w) = true → prefixState A prepass i x = 0 := by
  induction i with
  | zero => exact hPrepass
  | succ i ih =>
    have hi' : i < future.val := by omega
    let j : Fin N := ⟨i, hi'.trans future.isLt⟩
    let Q := attemptPlacement n N extra future w
    have hOld : ∀ x, x Q = true → prefixState A prepass i x = 0 := ih hi'.le
    rw [prefixState_succ A prepass i j.isLt, circuit_run]
    let first := (A j).firstPorts.circuit N
    let format := (A j).formatRecord
    let marked := placedCircuit (extra := extra) j (A j).second (A j).anchor
    let second := (A j).secondPorts.circuit N
    change ∀ x, x Q = true → runLayered second (runLayered marked
      (runLayered format (runLayered first (prefixState A prepass i)))) x = 0
    have hFirst : ∀ x, x Q = true → runLayered first (prefixState A prepass i) x = 0 := by
      unfold first MarkedReplyPorts.circuit
      exact blank_embed ((A j).firstPorts.placement N) _ Q (laterAux_off_reply (A j).firstPorts future w hw) _ hOld
    have hFormat' := blank_targets format Q (hFormat j hi') _ hFirst
    have hMarkedOff : Q ∉ Set.range (attemptPlacement n N extra j) := by
      rintro ⟨v, hv⟩
      have hv' : v ∉ Set.range (proverCore n) := by
        rintro ⟨u, rfl⟩
        rw [attemptPlacement_core] at hv
        exact laterAux_off_core future w hw ⟨u, hv⟩
      have hNe : j ≠ future := fun h => hi'.ne (congrArg Fin.val h)
      exact attemptPlacement_disjoint_ancillas n N extra j future hNe v w hv' hw hv
    have hMarked : ∀ x, x Q = true → runLayered marked (runLayered format (runLayered first (prefixState A prepass i))) x = 0 := by
      unfold marked placedCircuit
      exact blank_embed (attemptPlacement n N extra j) _ Q hMarkedOff _ hFormat'
    unfold second MarkedReplyPorts.circuit
    exact blank_embed ((A j).secondPorts.placement N) _ Q (laterAux_off_reply (A j).secondPorts future w hw) _ hMarked

end QSampVerif.HNTest.NativeLabel
