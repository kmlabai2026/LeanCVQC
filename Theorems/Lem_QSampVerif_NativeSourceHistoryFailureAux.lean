import Theorems.Lem_QSampVerif_NativeSourceHistoryFailureMark

set_option autoImplicit false
set_option maxRecDepth 11500
set_option maxHeartbeats 3400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativePacket
open scoped BigOperators Classical Matrix

/-- Current diagnostic axes are drawn independently of the kept prefix.
Their draw can be moved outside the counter projection and stored state. -/
theorem sourceHistory_keepFailure_auxAverage {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (i : Fin rounds) (blocks : Fin rounds → Qubits (rspAttemptCoinWidth S κ L bits))
    (z : Fin modes.length → Bool × Option SourceDefectFamily) (c : SourceCounters i.val modes.length d)
    (entry : Bool × Option SourceDefectFamily) :
    let W := sourceAuxBlockWidth bits
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let x := fun aux => sourceHistoryOfBlocks S κ L blocks z aux
    (∑ aux : Fin rounds → Qubits W, (∏ k, μ (aux k)) *
      sourceHistoryFailureValue S reference right P C₀ d κ L modes code clip anchor i c entry (x aux)) =
      ∑ aux : Fin rounds → Qubits W, (∏ k, μ (aux k)) * ∑ a : Qubits W, μ a *
        sourceHistoryFailureValueAt S reference right P C₀ d κ L modes code clip anchor i c entry
          (a ∘ coreWire (tagSampleBits bits) (19+1)) (x aux) := by
  intro W μ x
  let count (aux : Fin rounds → Qubits W) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :=
    (x aux).counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p
  let state (aux : Fin rounds → Qubits W) := nativeArenaHistoryKet
    ((x aux).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) i.val
  let score (k : SourceCounters i.val modes.length d) (φ : QState (nativeSourceWidth P.n i.val)) (a : Qubits W) :=
    if k = c then sourceFailureAtEntry S P d κ L modes code anchor i c φ (a ∘ coreWire (tagSampleBits bits) (19+1)) entry else 0
  calc
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ aux : Fin rounds → Qubits W,
        (∏ k, μ (aux k)) * score (count aux p) (state aux p) (aux i) := by
      simp only [sourceHistoryFailureValue,sourceHistoryFailureValueAt,Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ aux : Fin rounds → Qubits W,
        (∏ k, μ (aux k)) * ∑ a : Qubits W, μ a * score (count aux p) (state aux p) a := by
      apply Finset.sum_congr rfl
      intro p _
      exact sourceHistory_currentAux_average S reference right P C₀ d κ L modes (sourceFirstDecoder code) code clip anchor i blocks z p score
    _ = _ := by
      simp only [sourceHistoryFailureValueAt,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro aux _
      rw [Finset.sum_comm]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
