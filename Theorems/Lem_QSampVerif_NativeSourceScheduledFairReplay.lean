import Theorems.Lem_QSampVerif_NativeSourceScheduledChronology
import Theorems.Lem_QSampVerif_NativeSourceScheduledFairPrefix
import Theorems.Lem_QSampVerif_NativeSourceInitialHistory
import Theorems.Lem_QSampVerif_NativeArenaFairHistory

set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 3200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts MarkedRuntimeAttempt
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The true coherent marked prefix is the sum of each fair seed and
its full original raw attempt history. All initialized seeds stay in
the physical basis, with their original common fair amplitude. -/
theorem scheduledFormattedPrefix_fairReplay {S : QFHEScheme} {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (message : Qubits (width original rounds modes.length bits) → Fin rounds → Bool → Str)
    (hd : d ≤ modes.length) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let place := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let fair := placedFairCoins P.n original rounds K bits w₀ w₁ w₂ reserved
    let fairWidth := protectedWidth original rounds bits + K*(bits+bits)
    let A := fun i => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip (anchor i)
    let word₀ := fun i : Fin rounds => diagnosisWord (original := original) (rawWidth := (A i).first.outW.length) bits C₀ d κ L modes i code clip
    let word₁ := fun i : Fin rounds => continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := fun i : Fin rounds => policyWord (original := original) bits C₀ d κ L modes i
    let words := scheduledWords original rounds bits w₀ w₁ w₂ C₀ d κ L modes
    (∀ i, M.time.eval (words i).length ≤ time) → (∀ i, (words i).length + time * pushMax M.tm.m ≤ cap) →
    (∀ i, D.time.eval (word₀ i).length ≤ t₀) → (∀ i, C.time.eval (word₁ i).length ≤ t₁) → (∀ i, B.time.eval (word₂ i).length ≤ t₂) →
    (∀ i, (word₀ i).length + t₀ * pushMax D.tm.m ≤ cap₀) → (∀ i, (word₁ i).length + t₁ * pushMax C.tm.m ≤ cap₁) →
    (∀ i, (word₂ i).length + t₂ * pushMax B.tm.m ≤ cap₂) →
    (∀ i, FormatWordSpec (original := original) (rawWidth := (A i).first.outW.length) S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip) →
    let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
    (∀ x : Qubits area, runLayered prepass (zeroState area) x ≠ 0 → ∀ (i : Fin rounds) (b : Bool),
      let ports := scheduledPorts (time := time) P base M hWidth i b
      ∀ j, x (arenaTail P.n rounds extra (ports.tape (ports.bank.input j))) = (padEnc (message (x ∘ place) i b)).getD j.val false) →
    let read := scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth
    let next := fun seed => scheduledHistoryKetStep (original := original) S reference right P bits C₀ d κ L modes code clip anchor (message seed) seed
    let live := fun t ht => (nativeArenaPrefixChart P.n rounds extra t ht).live
    ∃ ready : Qubits fairWidth → Qubits area, ∃ log : ∀ t, t ≤ rounds → Qubits fairWidth → NativeArenaHistory (ScheduledHistoryReport P) t → Qubits area,
      (∀ a, ready a ∘ fair = a) ∧
      (runLayered prepass (zeroState area) = ∑ a : Qubits fairWidth, (uniformFactor ^ fairWidth) • basisAmplitudes (ready a)) ∧
      (∀ t ht a p, log t ht a p ∘ place = ready a ∘ place) ∧
      (∀ t ht a p, log t ht a p ∘ fair = a) ∧
      (∀ t ht a p, nativeArenaHistoryRead read (log t ht a p) t = p) ∧
      (∀ t ht a p (i : Fin rounds), i.val < t → log t ht a p (attemptPlacement P.n rounds extra i (outcome P.n .expectedBad)) =
        markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i (ready a ∘ place)) 2) ∧
      ∀ t ht, prefixState A prepass t = ∑ a : Qubits fairWidth, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t,
        Steane.spectatorAmplitude (live t ht) (log t ht a p)
          ((uniformFactor ^ fairWidth) • nativeArenaHistoryKet (next (ready a ∘ place)) (zeroState P.n) t p) := by
  intro K w₀ w₁ w₂ base reserved extra area place fair fairWidth A word₀ word₁ word₂ words hMsgTime hMsgCap
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord prepass hMessage read next live
  classical
  obtain ⟨ready,_,hFair,hPrepass,hAmplitude⟩ := scheduledAfterFair_basisFamily P original rounds bits w₀ w₁ w₂ C₀ d κ L
    modes M hWidth hd hMsgTime hMsgCap
  have hFactor : uniformFactor ≠ 0 := by
    intro h
    have hNorm := uniformFactor_norm_sq 1
    norm_num [h] at hNorm
  have hOccupied (a : Qubits fairWidth) : runLayered prepass (zeroState area) (ready a) ≠ 0 :=
    (hAmplitude a).trans_ne (pow_ne_zero fairWidth hFactor)
  have hReplay (a : Qubits fairWidth) := by
    have hStart := scheduledCircuit_initialHistory P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth hd hMsgTime hMsgCap
      (ready a) (message (ready a ∘ place)) (hOccupied a) (hMessage (ready a) (hOccupied a))
    exact scheduledFormattedPrefix_history (original := original) (time := time) reference right P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor (message (ready a ∘ place))
      hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord (ready a) hStart.1 hStart.2.1 hStart.2.2.1 hStart.2.2.2.1 hStart.2.2.2.2
  choose rec hFrame hSide hRead hRun using hReplay
  let log (t : ℕ) (ht : t ≤ rounds) (a : Qubits fairWidth) (p : NativeArenaHistory (ScheduledHistoryReport P) t) := rec a t ht p
  have hKeep (t : ℕ) (ht : t ≤ rounds) (a : Qubits fairWidth) (p : NativeArenaHistory (ScheduledHistoryReport P) t) :
      log t ht a p ∘ place = ready a ∘ place := by
    funext j
    exact hFrame a t ht p (place j) (fun i _ =>
      scheduledHistoryTouched_off_seed (time := time) P original K bits w₀ w₁ w₂ M hWidth j i)
  have hProtected (t : ℕ) (ht : t ≤ rounds) (a : Qubits fairWidth) (p : NativeArenaHistory (ScheduledHistoryReport P) t) :
      log t ht a p ∘ fair = a :=
    (congrArg (fun v => v ∘ fairCoins original rounds K bits) (hKeep t ht a p)).trans (hFair a)
  exact ⟨ready,log,hFair,hPrepass,hKeep,hProtected,fun t ht a p => hRead a t ht p,fun t ht a p => hSide a t ht p,
    fun t ht => runPrefix_fairHistory_sum A prepass t ready (uniformFactor ^ fairWidth) (live t ht) (log t ht)
      (fun a p => nativeArenaHistoryKet (next (ready a ∘ place)) (zeroState P.n) t p) hPrepass (fun a => hRun a t ht)⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
