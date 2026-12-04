import Theorems.Lem_QSampVerif_NativeSourceHistoryInputCausality
import Theorems.Lem_QSampVerif_NativeSourceHistorySeedAverage
import Theorems.Lem_QSampVerif_RSPMarkedCurrentAverage

set_option autoImplicit false
set_option maxRecDepth 9200
set_option maxHeartbeats 2100000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

def sourceHistoryOfBlocks {rounds K bits : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (blocks : Fin rounds → Qubits (rspAttemptCoinWidth S κ L bits))
    (z : Fin K → Bool × Option SourceDefectFamily) (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) :
    NativeSourceHistoryInputs rounds K bits :=
  let e := rspCoinTapeBlocks rounds (rspAttemptCoinWidth S κ L bits)
  NativeSourceHistoryInputs.ofBlocks (List.ofFn (e.symm blocks)) (sourceTapeOfEntries z) aux

theorem sourceHistoryOfBlocks_coins {rounds K bits : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (blocks : Fin rounds → Qubits (rspAttemptCoinWidth S κ L bits))
    (z : Fin K → Bool × Option SourceDefectFamily) (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits))
    (i : Fin rounds) : (sourceHistoryOfBlocks S κ L blocks z aux).coins S κ L i.val =
      rspAttemptCoinsAt S κ L bits 0 (List.ofFn (blocks i)) := by
  change rspAttemptCoinsAt S κ L bits i.val (List.ofFn ((rspCoinTapeBlocks rounds _).symm blocks)) = _
  rw [rspAttemptCoinsAt_block,Equiv.apply_symm_apply]

/-- The test or preparation seed in the current original attempt can be
averaged afresh when both the conditioning counters and the live state
are read from the strict earlier recorded prefix. -/
theorem sourceHistory_currentBlock_average {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (i : Fin rounds) (z : Fin modes.length → Bool × Option SourceDefectFamily)
    (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits))
    (p : NativeArenaHistory (ScheduledHistoryReport P) i.val)
    (score : SourceCounters i.val modes.length d → QState (nativeSourceWidth P.n i.val) → RSPAttemptCoins S κ L bits → ℝ) :
    let W := rspAttemptCoinWidth S κ L bits
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let x := fun blocks => sourceHistoryOfBlocks S κ L blocks z aux
    let count := fun blocks => (x blocks).counters S right decode C₀ d κ L clip modes p
    let state := fun blocks => nativeArenaHistoryKet ((x blocks).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) i.val p
    (∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) * score (count blocks) (state blocks) ((x blocks).coins S κ L i.val)) =
      ∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) *
        (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun tags =>
          rspFairAverage fun equatorial => rspFairAverage fun keygen => rspFairAverage fun encrypt =>
            score (count blocks) (state blocks) ⟨keep,test,tags,equatorial,keygen,encrypt⟩) := by
  intro W μ x count state
  have hCoin (blocks : Fin rounds → Qubits W) : (x blocks).coins S κ L i.val = rspAttemptCoinsAt S κ L bits 0 (List.ofFn (blocks i)) :=
    sourceHistoryOfBlocks_coins S κ L blocks z aux i
  have hNorm : ∑ a, μ a = 1 := by
    simpa only [μ,rspFairAverage,Finset.mul_sum,mul_one] using rspFairAverage_const W 1
  let read (blocks : Fin rounds → Qubits W) := (count blocks,state blocks)
  have hPrefix (a b : Fin rounds → Qubits W) (h : ∀ j, j ≠ i → a j = b j) : read a = read b := by
    have hOld (j : ℕ) (hj : j < i.val) : (x a).coins S κ L j = (x b).coins S κ L j := by
      let f : Fin rounds := ⟨j,hj.trans i.isLt⟩
      have ha := sourceHistoryOfBlocks_coins S κ L a z aux f
      have hb := sourceHistoryOfBlocks_coins S κ L b z aux f
      exact ha.trans ((congrArg (fun v => rspAttemptCoinsAt S κ L bits 0 (List.ofFn v))
        (h f (Fin.ne_of_lt hj))).trans hb.symm)
    have hc := NativeSourceHistoryInputs.prefix_congr S reference right P C₀ d κ L modes decode code clip anchor i.val i.isLt.le
      (x a) (x b) hOld (fun _ _ => ⟨rfl,rfl,rfl⟩) (fun _ _ _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩)
      (fun _ _ => ⟨rfl,rfl⟩)
    exact Prod.ext (hc.2 p) (congrFun hc.1 p)
  simp_rw [hCoin]
  change (∑ blocks, (∏ j, μ (blocks j)) *
    (fun e a => score e.1 e.2 (rspAttemptCoinsAt S κ L bits 0 (List.ofFn a))) (read blocks) (blocks i)) = _
  rw [independentTapeCurrent_average i μ hNorm read
    (fun e a => score e.1 e.2 (rspAttemptCoinsAt S κ L bits 0 (List.ofFn a))) hPrefix]
  apply Finset.sum_congr rfl
  intro blocks _
  apply congrArg ((∏ j, μ (blocks j)) * ·)
  exact (by simpa only [μ,rspFairAverage,Finset.mul_sum] using
    rspAttemptCoinBlock_average S κ L bits (score (count blocks) (state blocks)))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
