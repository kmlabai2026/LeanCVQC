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

/-- A native stage preserves a blank basis coordinate outside all mixing targets. -/
theorem runLayered_blank_targets {m : ℕ} (C : Layered m) (j : Fin m)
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

theorem MarkedReplyPorts.placement_off_aux {n N extra : ℕ} {s : RoundStep n} (B : MarkedReplyPorts s extra)
    (future : Fin N) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) :
    attemptPlacement n N extra future w ∉ Set.range (B.placement N) := by
  rintro ⟨j, h⟩
  have hPlace := B.placement_mem_core_or_tail N j
  rw [h] at hPlace
  exact hPlace.elim (laterAux_off_core future w hw) (laterAux_off_tail future w)

theorem attemptPlacement_aux_off_other {n N extra : ℕ} {i future : Fin N} (h : i ≠ future)
    (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) :
    attemptPlacement n N extra future w ∉ Set.range (attemptPlacement n N extra i) := by
  rintro ⟨v, hv⟩
  have hV : v ∉ Set.range (proverCore n) := by
    rintro ⟨u, rfl⟩
    rw [attemptPlacement_core] at hv
    exact laterAux_off_core future w hw ⟨u,hv⟩
  exact attemptPlacement_disjoint_ancillas n N extra i future h v w hV hw hv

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
      exact blank_embed ((A j).firstPorts.placement N) _ Q ((A j).firstPorts.placement_off_aux future w hw) _ hOld
    have hFormat' := runLayered_blank_targets format Q (hFormat j hi') _ hFirst
    have hMarkedOff : Q ∉ Set.range (attemptPlacement n N extra j) :=
      attemptPlacement_aux_off_other (fun h => hi'.ne (congrArg Fin.val h)) w hw
    have hMarked : ∀ x, x Q = true → runLayered marked (runLayered format (runLayered first (prefixState A prepass i))) x = 0 := by
      unfold marked placedCircuit
      exact blank_embed (attemptPlacement n N extra j) _ Q hMarkedOff _ hFormat'
    unfold second MarkedReplyPorts.circuit
    exact blank_embed ((A j).secondPorts.placement N) _ Q ((A j).secondPorts.placement_off_aux future w hw) _ hMarked

/-- Any formatter confined to its private tail and current chart
preserves all unused coordinates of every later chart. -/
theorem MarkedRuntimeAttempt.prefixState_blank_aux_of_formatPlacement {n N extra : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra))
    (future : Fin N) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n))
    (hPrepass : ∀ x, x (attemptPlacement n N extra future w) = true →
      runLayered prepass (zeroState (arenaWidth n N extra)) x = 0)
    (hFormat : ∀ i : Fin N, ∀ l ∈ (A i).formatRecord, ∀ g ∈ l, ∀ u,
      historyMixingWire g = some u →
        u ∈ Set.range (arenaTail n N extra) ∨ u ∈ Set.range (attemptPlacement n N extra i))
    (i : ℕ) (hi : i ≤ future.val) :
    ∀ x, x (attemptPlacement n N extra future w) = true → prefixState A prepass i x = 0 := by
  apply MarkedRuntimeAttempt.prefixState_blank_aux A prepass future w hw hPrepass _ i hi
  intro j hj l hl g hg hMix
  rcases hFormat j l hl g hg _ hMix with hTail | hCurrent
  · exact laterAux_off_tail future w hTail
  · exact attemptPlacement_aux_off_other (fun h => hj.ne (congrArg Fin.val h)) w hw hCurrent

/-- The first literal prover reply leaves every local formatter and
extraction coordinate clean whenever it was clean at entry. -/
theorem MarkedRuntimeAttempt.firstReply_blank_aux {n N extra : ℕ}
    (A : MarkedRuntimeAttempt n N extra) (i : Fin N) (w : Fin (width n))
    (hw : w ∉ Set.range (proverCore n)) (ψ : QState (arenaWidth n N extra))
    (hBlank : ∀ x, x (attemptPlacement n N extra i w) = true → ψ x = 0) :
    ∀ x, x (attemptPlacement n N extra i w) = true → runLayered (A.firstPorts.circuit N) ψ x = 0 := by
  unfold MarkedReplyPorts.circuit
  exact blank_embed (A.firstPorts.placement N) _ _ (A.firstPorts.placement_off_aux i w hw) _ hBlank

end QSampVerif.HNTest.NativeLabel
