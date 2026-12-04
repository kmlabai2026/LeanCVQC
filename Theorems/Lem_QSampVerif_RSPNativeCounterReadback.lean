import Theorems.Lem_QSampVerif_RSPNativeMarkedResultCounters
import Theorems.Lem_QSampVerif_RSPNativeMarkedCausality
import Theorems.Lem_QSampVerif_RSPNativeMarkedAbortCarry

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- The completed physical records read the exact counted failures
and absorbing abort of the original indexed source transcript. -/
def CounterWiresCorrect {S : QFHEScheme} {n rounds extra seedWidth : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n rounds extra) → RSPMarkedTape modes.length)
    (t : ℕ) (x : Qubits (arenaWidth n rounds extra)) : Prop :=
  let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n rounds extra ∘ seed))
  let count := fun j => nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape j x
  (∀ j < t, outcomeRead x .failure j = (rspIndexedMarkedCounterReport decode C₀ d modes coins (rawReply A clip x)
    (tape x) (fun k => !goodHistoryRead x k) (outcomeRead x .expectedBad) j (count j).keeps.val).countedFailure (count j)) ∧
  (∀ j < t, outcomeRead x .abortNext j = (count (j+1)).aborted)

/-- An occupied predecessor with the same protected history suffices to
verify the compiled reads at every clock of the actual source prefix. -/
theorem prefixCounterWiresCorrect_of_updates {S : QFHEScheme} {n rounds extra seedWidth : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra))
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n rounds extra) → RSPMarkedTape modes.length) (right : Bool) :
    let area := arenaWidth n rounds extra
    let readSeed (x : Qubits area) := List.ofFn (x ∘ arenaTail n rounds extra ∘ seed)
    let coins (x : Qubits area) := fun j => rspAttemptCoinsAt S κ L bits j (readSeed x)
    (∀ (i : Fin rounds) (y : Qubits area), prefixState A prepass (i.val+1) y ≠ 0 →
      let policy := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes (coins y) (tape y) i.val)
      ∃ x, prefixState A prepass i.val x ≠ 0 ∧ readSeed y = readSeed x ∧ tape y = tape x ∧
        (∀ j < i.val, rawReply A clip y j = rawReply A clip x j ∧ goodHistoryRead y j = goodHistoryRead x j ∧
          ∀ w : NativeMarkedOutcome.Wire, w ≠ .good → outcomeRead y w j = outcomeRead x w j) ∧
        outcomeRead y .expectedBad i.val = policy 2 ∧
        outcomeRead y .failure i.val = (policy 0 && !(goodHistoryRead y i.val)) ∧
        outcomeRead y .abortNext i.val =
          (priorAbortRead i x || ((policy 0 && (goodHistoryRead y i.val == policy 2)) || policy 1))) →
    ∀ t ≤ rounds, ∀ y, prefixState A prepass t y ≠ 0 →
      CounterWiresCorrect (S := S) A decode C₀ d κ L bits clip modes seed tape t y := by
  intro area readSeed coins hStep t ht
  let count (j : ℕ) (x : Qubits area) := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape j x
  let report (j : ℕ) (x : Qubits area) := rspIndexedMarkedCounterReport decode C₀ d modes (coins x) (rawReply A clip x)
    (tape x) (fun k => !goodHistoryRead x k) (outcomeRead x .expectedBad) j (count j x).keeps.val
  induction t with
  | zero => simp [CounterWiresCorrect]
  | succ t ih =>
    intro y hy
    let i : Fin rounds := ⟨t,ht⟩
    obtain ⟨x,hx,hSeed,hTape,hRead,hSide,hFailure,hNext⟩ := hStep i y hy
    obtain ⟨hOldFailure,hOldAbort⟩ := ih i.isLt.le x hx
    have hCoin : coins y = coins x := by
      funext j
      exact congrArg (rspAttemptCoinsAt S κ L bits j) hSeed
    have hCount (j : ℕ) (hj : j ≤ t) : count j y = count j x := by
      change rspIndexedMarkedCounters _ _ _ _ (coins y) _ (tape y) _ _ j =
        rspIndexedMarkedCounters _ _ _ _ (coins x) _ (tape x) _ _ j
      rw [hTape]
      apply rspIndexedMarkedCounters_prefix_congr
      · intro k _
        exact congrFun hCoin k
      · intro k hk
        exact (hRead k (hk.trans_le hj)).1
      · intro k hk
        exact congrArg Bool.not (hRead k (hk.trans_le hj)).2.1
      · intro k hk
        exact (hRead k (hk.trans_le hj)).2.2 .expectedBad (by decide)
    have hReport (j : ℕ) (hj : j < t) : report j y = report j x := by
      obtain ⟨hReply,hSign,hOut⟩ := hRead j hj
      simp only [report,hCoin,hTape,hCount j hj.le,rspIndexedMarkedCounterReport,rspIndexedWin,hReply,hSign,
        hOut .expectedBad (by decide)]
    have hPrior : priorAbortRead i x = (count t y).aborted := by
      rw [priorAbortRead_eq_outcomeRead]
      change (if 0 < t then outcomeRead x .abortNext (t-1) else false) = _
      by_cases h : 0 < t
      · rw [if_pos h,hOldAbort (t-1) (Nat.sub_lt h (by decide))]
        change (count (t-1+1) x).aborted = _
        rw [show t-1+1 = t by omega,hCount t le_rfl]
      · rw [if_neg h,show t = 0 by omega]
        rfl
    have hCurrent := markedPolicyValues_indexedCounters decode C₀ d modes (coins y) (rawReply A clip y)
      (tape y) (fun k => !goodHistoryRead y k) (outcomeRead y .expectedBad) t right
    dsimp only at hCurrent
    simp only [Bool.not_not] at hCurrent
    change (∀ j < t+1, outcomeRead y .failure j = (report j y).countedFailure (count j y)) ∧
      (∀ j < t+1, outcomeRead y .abortNext j = (count (j+1) y).aborted)
    constructor
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hBefore | rfl
      · rw [(hRead j hBefore).2.2 .failure (by decide),hReport j hBefore,hCount j hBefore.le]
        exact hOldFailure j hBefore
      · rw [hFailure]
        exact hCurrent.1
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hBefore | rfl
      · rw [(hRead j hBefore).2.2 .abortNext (by decide),hCount (j+1) hBefore]
        exact hOldAbort j hBefore
      · rw [hNext,hPrior,← hSide]
        exact hCurrent.2

end QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt
