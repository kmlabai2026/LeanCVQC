import Theorems.Lem_QSampVerif_NativeSourceScheduledChronology
import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterRun

set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout NativePacket MarkedRuntimeAttempt MarkedReplyPorts
open Turing NativeTapeTemplate BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The original counter and attempt-tag decoders read only fixed
classical spectators of the elapsed source charts. -/
theorem nativeMarkedRunHistory_agree {S : QFHEScheme} {n rounds extra seedWidth k : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n rounds extra) → RSPMarkedTape modes.length)
    (i : ℕ) (live : Fin k ↪ Fin (arenaWidth n rounds extra)) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (x y : Qubits (arenaWidth n rounds extra))
    (h : ∀ j, j ∉ Set.range live → x j = y j) (hTape : tape x = tape y) :
    nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x =
        nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i y ∧
      nativeMarkedRunAttempt (S := S) A decode C₀ d κ L bits clip modes seed tape i x =
        nativeMarkedRunAttempt (S := S) A decode C₀ d κ L bits clip modes seed tape i y := by
  have hSeed : x ∘ arenaTail n rounds extra ∘ seed = y ∘ arenaTail n rounds extra ∘ seed :=
    funext (fun j => h _ (nativeArenaChartSupport_tail hLive (seed j)))
  have hGood : goodHistoryRead x = goodHistoryRead y := by
    funext j
    by_cases hj : j < rounds
    · simp only [goodHistoryRead,dif_pos hj]
      exact h _ (nativeArenaChartSupport_record hLive ⟨j,hj⟩ _ (kept n).historyOffData)
    · simp only [goodHistoryRead,dif_neg hj]
  have hExpected : outcomeRead x .expectedBad = outcomeRead y .expectedBad := by
    funext j
    by_cases hj : j < rounds
    · simp only [outcomeRead,dif_pos hj]
      exact h _ (nativeArenaChartSupport_record hLive ⟨j,hj⟩ _ ((kept n).outcomeOff .expectedBad (by decide)))
    · simp only [outcomeRead,dif_neg hj]
  have hRaw : rawReply A clip x = rawReply A clip y := by
    funext j
    by_cases hj : j < rounds
    · let a := A ⟨j,hj⟩
      have h₀ : x ∘ arenaTail n rounds extra ∘ a.firstPorts.report = y ∘ arenaTail n rounds extra ∘ a.firstPorts.report :=
        funext (fun r => h _ (nativeArenaChartSupport_tail hLive (a.firstPorts.report r)))
      have h₁ : x ∘ arenaTail n rounds extra ∘ a.secondPorts.report = y ∘ arenaTail n rounds extra ∘ a.secondPorts.report :=
        funext (fun r => h _ (nativeArenaChartSupport_tail hLive (a.secondPorts.report r)))
      simp only [rawReply,dif_pos hj]
      exact Prod.ext (congrArg (fun f => (List.ofFn f).take clip) h₀) (congrArg (fun f => (List.ofFn f).take clip) h₁)
    · simp only [rawReply,dif_neg hj]
  have hCounts : nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x =
      nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i y := by
    unfold nativeMarkedRunCounters
    rw [hSeed,hGood,hExpected,hRaw,hTape]
  refine ⟨hCounts,?_⟩
  unfold nativeMarkedRunAttempt
  dsimp only
  rw [hCounts,hSeed,hGood,hExpected,hRaw,hTape]

namespace MarkedSourcePrepass

/-- Every saved raw reply, sign, and label is a spectator of the
entangled quantum history. -/
theorem scheduledHistoryRead_agree {rounds cap time k : ℕ} {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) :
    let extra := base+(2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    ∀ (live : Fin k ↪ Fin (arenaWidth P.n rounds extra)) (used : Set (Fin rounds)), nativeArenaChartSupport live used →
      ∀ x y : Qubits (arenaWidth P.n rounds extra), (∀ j, j ∉ Set.range live → x j = y j) →
        (fun j => scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth j x) =
          (fun j => scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth j y) := by
  intro extra live used hLive x y h
  funext j
  by_cases hj : j < rounds
  · let i : Fin rounds := ⟨j,hj⟩
    let p := scheduledPorts (time := time) P base M hWidth i false
    let q := scheduledPorts (time := time) P base M hWidth i true
    simp only [scheduledHistoryRead,dif_pos hj]
    exact nativeArenaAttemptRead_congr live (attemptPlacement P.n rounds extra i)
      (p.report.trans (arenaTail P.n rounds extra)) (q.report.trans (arenaTail P.n rounds extra))
      (fun _ => nativeArenaChartSupport_tail hLive _) (fun _ => nativeArenaChartSupport_tail hLive _)
      (nativeArenaChartSupport_record hLive i _ (kept P.n).historyOffData)
      (fun j => nativeArenaChartSupport_record hLive i _ ((reentry P.n).answerOff j)) x y h
  · simp only [scheduledHistoryRead,dif_neg hj]

end MarkedSourcePrepass

end QSampVerif.HNTest.NativeLabel
