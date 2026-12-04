import Theorems.Lem_QSampVerif_NativeSourceHistoryNormalization
import Theorems.Lem_QSampVerif_NativeSourceScheduledTerminalPayoff
import Theorems.Lem_QSampVerif_NativeSourceStoppedMarkLaw

set_option autoImplicit false
set_option maxHeartbeats 2850000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped BigOperators Classical

/-- Average the same original history payoff with the exact paper mark
law, holding the original private verifier coins and replay fixed. -/
noncomputable def sourceHistoryExactAverage {original rounds K bits : ℕ} (d : ℕ)
    (F : NativeSourceHistoryInputs rounds K bits → ℝ) : ℝ :=
  rspFairAverage fun s : Qubits (protectedWidth original rounds bits) =>
    ∑ z : Fin K → Bool × Option SourceDefectFamily,
      (∏ i, sourceMarkCoin ((d : ℝ)/(2*K)) (z i).1 * sourceDefectFamilyLaw (z i).2) *
        F (NativeSourceHistoryInputs.ofBlocks (List.ofFn (sourceProtectedCoinBlocks original rounds bits s).1)
          (sourceTapeOfEntries z) (sourceProtectedCoinBlocks original rounds bits s).2)

/-- The weighted source payoff charges dyadic mark and family rounding
once, averaged over the same private source and continuation tapes. -/
theorem sourceHistoryExactAverage_le {original rounds K bits : ℕ}
    (d : ℕ) (B : ℝ) (hr : (d : ℝ)/(2*K) ∈ Set.Icc 0 1)
    (F : NativeSourceHistoryInputs rounds K bits → ℝ) (hF : ∀ x, F x ∈ Set.Icc 0 B) :
    sourceHistoryExactAverage (original := original) d F ≤
      sourceHistoryAverage (original := original) d F + B * (((K * 121 : ℕ) : ℝ) / (2^bits : ℕ)) := by
  let width := protectedWidth original rounds bits
  let payoff (s : Qubits width) (z : Fin K → Bool × Option SourceDefectFamily) :=
    F (NativeSourceHistoryInputs.ofBlocks (List.ofFn (sourceProtectedCoinBlocks original rounds bits s).1)
      (sourceTapeOfEntries z) (sourceProtectedCoinBlocks original rounds bits s).2)
  let f (s : Qubits width) := ∑ z : Fin K → Bool × Option SourceDefectFamily,
    (∏ i, sourceMarkCoin ((d : ℝ)/(2*K)) (z i).1 * sourceDefectFamilyLaw (z i).2) * payoff s z
  let g (s : Qubits width) := ∑ z : Fin K → Bool × Option SourceDefectFamily,
    (∏ i, sourceTapeEntryWeight K bits d (z i)) * payoff s z
  let err := B * (((K * 121 : ℕ) : ℝ) / (2^bits : ℕ))
  have hPoint (s : Qubits width) : f s ≤ g s + err := by
    have h := nativeSourceMarkedTicketPayoff_le K bits ((d : ℝ)/(2*K)) hr B (payoff s) (fun z => hF _)
    have he : |f s-g s| ≤ err := h
    have h := (le_abs_self (f s-g s)).trans he
    linarith only [h]
  change rspFairAverage f ≤ rspFairAverage g + err
  rw [← rspFairAverage_const width err,← rspFairAverage_add]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hPoint s)) (by positivity)

theorem nativeSourceHistoryCounterPayoff_mem_Icc {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (pay : SourceCounters rounds modes.length d → ℝ)
    (B : ℝ) (hPay : ∀ c, pay c ∈ Set.Icc 0 B) :
    nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay x ∈ Set.Icc 0 B := by
  let state (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) :=
    nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) rounds p
  let c (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) :=
    x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p
  constructor
  · exact Finset.sum_nonneg (fun p _ => mul_nonneg (hPay (c p)).1 (by unfold bornWeight; positivity))
  · change (∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds, pay (c p)*bornWeight (state p)) ≤ B
    calc
      _ ≤ ∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds, B * bornWeight (state p) := by
        exact Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right (hPay (c p)).2 (by unfold bornWeight; positivity))
      _ = B := by
        rw [← Finset.mul_sum,x.history_sum_bornWeight S reference right P C₀ d κ L modes code clip anchor rounds le_rfl,mul_one]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
