import Theorems.Lem_QSampVerif_NativeSourceHistoryProductLaw
import Theorems.Lem_QSampVerif_NativeSourceHistoryTestAverage

set_option autoImplicit false
set_option maxRecDepth 10400
set_option maxHeartbeats 2900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped BigOperators Classical Matrix

noncomputable def NativeSourceHistoryInputs.counterValue {rounds bits t : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (code : Str)
    (clip : ℕ) (anchor : Fin rounds → Fin 9) (c : SourceCounters t modes.length d)
    (E : Matrix (Qubits P.n) (Qubits P.n) ℂ) (x : NativeSourceHistoryInputs rounds modes.length bits) : ℝ :=
  ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t,
    if x.counters S right decode C₀ d κ L clip modes p = c then
      sourceEffectValue (embedOp E (nativeSourceLiveCore P.n t))
        (nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t p) else 0

noncomputable def NativeSourceHistoryInputs.tagWeight {rounds bits t : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (code : Str)
    (clip : ℕ) (anchor : Fin rounds → Fin 9) (c : SourceCounters t modes.length d) (tag : SourceAttempt)
    (x : NativeSourceHistoryInputs rounds modes.length bits) : ℝ :=
  ∑ p : NativeArenaHistory (ScheduledHistoryReport P) (t+1),
    if x.counters S right decode C₀ d κ L clip modes p.1 = c ∧ x.tag S right decode C₀ d κ L clip modes p = tag then
      bornWeight (nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) (t+1) p) else 0

noncomputable def NativeSourceHistoryInputs.branchWeight {rounds bits t : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (code : Str)
    (clip : ℕ) (anchor : Fin rounds → Fin 9) (c : SourceCounters t modes.length d) (b : Bool)
    (x : NativeSourceHistoryInputs rounds modes.length bits) : ℝ :=
  ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t,
    if x.counters S right decode C₀ d κ L clip modes p = c ∧ rspIndexedChoice C₀ modes.length d (x.coins S κ L) t = b then
      bornWeight (nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t p) else 0

/-- The two exact recorded prefixes give the observed next test-win
identity at the same physical counter projection. -/
theorem nativeSourceRecordedTestWin_eq_effect {A : Type*} [Fintype A] {rounds bits width : ℕ} (S : QFHEScheme)
    (reference : Question 9) (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str)
    (clip : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (c : SourceCounters i.val modes.length d) (X : NativeMarkedCounterTrajectory width modes.length d)
    (core : Fin P.n ↪ Fin width) (seed : A → NativeSourceHistoryInputs rounds modes.length bits) (w : ℝ)
    (hFit₀ : ∀ coin : RSPAttemptCoins S κ L bits,
      let t := sourceTrial (sampleSourceCoins (bits+120) coin.test)
      let msg := rspAttemptFirstPacket (.test t) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (hFit₁ : ∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) :
    let K := modes.length
    let original := rounds*rspAttemptCoinWidth S κ L bits
    let decode := sourceFirstDecoder code
    let E := sampledSourceWinEffect S κ L (bits+120) (markedOriginalStep P (2*i.val)) (markedOriginalStep P (2*i.val+1)) decode
    let F := NativeSourceHistoryInputs.tagWeight S reference right P C₀ d κ L modes decode code clip anchor c .testWin
    let G := NativeSourceHistoryInputs.counterValue S reference right P C₀ d κ L modes decode code clip anchor c E
    (∀ H : NativeSourceHistoryInputs rounds K bits → ℝ,
      w * (∑ a, H (seed a)) = rspFairAverage fun s : Qubits (protectedWidth original rounds bits) =>
        ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) *
          H (NativeSourceHistoryInputs.ofBlocks (List.ofFn (sourceProtectedCoinBlocks original rounds bits s).1)
            (sourceTapeOfEntries z) (sourceProtectedCoinBlocks original rounds bits s).2)) →
    X.tagMass i.val c .testWin = w * (∑ a, F (seed a)) →
    (X.counterEffect i.val c core E).re = w * (∑ a, G (seed a)) →
    X.tagMass i.val c .testWin = (1 - (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits) * (X.counterEffect i.val c core E).re := by
  intro K original decode E F G hSeed hTag hEffect
  rw [hTag,hEffect]
  exact sourceHistoryInputs_liftRate S κ L d seed w _ F G hSeed
    (fun aux z => sourceHistory_testWin_average S reference right P C₀ d κ L modes code clip hC hd hdK anchor i z aux c hFit₀ hFit₁)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
