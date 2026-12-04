import Theorems.Lem_QSampVerif_NativeSourceHistoryTestWin
import Theorems.Lem_QSampVerif_NativeSourceMarkedHistoryCurrent

set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 3150000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval
open scoped BigOperators Classical

theorem rspChoosePreparation_testAverage (C₀ K d bits : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) (a : ℝ) :
    (rspFairAverage fun keep : Qubits bits => if rspChoosePreparation C₀ K d keep then 0 else a) =
      (1 - (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits) * a := by
  have hKeep : (rspFairAverage fun keep : Qubits bits => if rspChoosePreparation C₀ K d keep then 1 else 0) =
      (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits := by
    unfold rspFairAverage
    rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,rspChoosePreparation_count C₀ K d bits hC hd hdK]
    ring
  have hPoint (keep : Qubits bits) : (if rspChoosePreparation C₀ K d keep then 0 else a) =
      (1 - (if rspChoosePreparation C₀ K d keep then 1 else 0)) * a := by
    cases rspChoosePreparation C₀ K d keep <;> simp
  simp_rw [hPoint]
  rw [rspFairAverage_mul_right,rspFairAverage_sub,rspFairAverage_const,hKeep]

/-- The six original coin fields integrate the exact test-win score
into the physical sampled win observable, with the true test probability. -/
theorem nativeSourceTestWin_freshScore {n k : ℕ} (S : QFHEScheme) (C₀ K d bits κ L : ℕ)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) (core : Fin n ↪ Fin k)
    (first second : RoundStep n) (decode : RSPFirstDecoder) (φ : QState k) :
    (rspFairAverage fun keep : Qubits bits => rspFairAverage fun test : Qubits (bits+120) =>
      rspFairAverage fun _ : Qubits (tagSampleBits bits) => rspFairAverage fun _ : Qubits 2 =>
      rspFairAverage fun g => rspFairAverage fun e => if rspChoosePreparation C₀ K d keep then 0 else
        nativeTestWinMassAtKeys S κ L (placeSourceRound core first) (placeSourceRound core second) decode
          (sourceTrial (sampleSourceCoins (bits+120) test)) φ g e) =
      (1 - (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits) *
        sourceEffectValue (embedOp (sampledSourceWinEffect S κ L (bits+120) first second decode) core) φ := by
  let W := sourceEffectValue (embedOp (sampledSourceWinEffect S κ L (bits+120) first second decode) core) φ
  have hInner (keep : Qubits bits) :
      (rspFairAverage fun test : Qubits (bits+120) => rspFairAverage fun tags : Qubits (tagSampleBits bits) =>
        rspFairAverage fun equatorial : Qubits 2 => rspFairAverage fun g => rspFairAverage fun e =>
          if rspChoosePreparation C₀ K d keep then 0 else
            nativeTestWinMassAtKeys S κ L (placeSourceRound core first) (placeSourceRound core second) decode
              (sourceTrial (sampleSourceCoins (bits+120) test)) φ g e) =
      if rspChoosePreparation C₀ K d keep then 0 else W := by
    cases h : rspChoosePreparation C₀ K d keep
    · simp only [Bool.false_eq_true,if_false,rspFairAverage_const,← nativeMarkedTestWinMass_keys_average]
      exact nativeMarkedPlacedTestWinMass_eq_effect core S κ L (bits+120) first second decode φ
    · simp
  simp_rw [hInner]
  exact rspChoosePreparation_testAverage C₀ K d bits hC hd hdK W

/-- At each fixed auxiliary tape, averaging the current original test
on the recorded counter event yields the same conditioned win effect. -/
theorem sourceHistory_testWin_average {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (anchor : Fin rounds → Fin 9) (i : Fin rounds) (z : Fin modes.length → Bool × Option SourceDefectFamily)
    (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) (c : SourceCounters i.val modes.length d)
    (hFit₀ : ∀ coin : RSPAttemptCoins S κ L bits,
      let t := sourceTrial (sampleSourceCoins (bits+120) coin.test)
      let msg := rspAttemptFirstPacket (.test t) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (hFit₁ : ∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) :
    let W := rspAttemptCoinWidth S κ L bits
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let decode := sourceFirstDecoder code
    let x := fun blocks => sourceHistoryOfBlocks S κ L blocks z aux
    let count := fun blocks p => (x blocks).counters S right decode C₀ d κ L clip modes p
    let state := fun blocks t => nativeArenaHistoryKet ((x blocks).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    let E := sampledSourceWinEffect S κ L (bits+120) first second decode
    (∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) * ∑ r : NativeArenaHistory (ScheduledHistoryReport P) (i.val+1),
      if count blocks r.1 = c ∧ (x blocks).tag S right decode C₀ d κ L clip modes r = .testWin then
        bornWeight (state blocks (i.val+1) r) else 0) =
      (1 - (rspKeepThreshold C₀ modes.length d bits : ℝ)/(2 : ℝ)^bits) *
        ∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) * ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val,
          if count blocks p = c then sourceEffectValue (embedOp E (nativeSourceLiveCore P.n i.val)) (state blocks i.val p) else 0 := by
  intro W μ decode x count state first second E
  let score (k : SourceCounters i.val modes.length d) (φ : QState (nativeSourceWidth P.n i.val)) (coin : RSPAttemptCoins S κ L bits) :=
    if k = c then (if rspChoosePreparation C₀ modes.length d coin.keep then 0 else
      nativeTestWinMassAtKeys S κ L (nativeOriginalSourceStep P i.val i.val false) (nativeOriginalSourceStep P i.val i.val true)
        decode (sourceTrial (sampleSourceCoins (bits+120) coin.test)) φ coin.keygen coin.encrypt) else 0
  let rate := 1 - (rspKeepThreshold C₀ modes.length d bits : ℝ)/(2 : ℝ)^bits
  let effect (blocks : Fin rounds → Qubits W) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :=
    if count blocks p = c then sourceEffectValue (embedOp E (nativeSourceLiveCore P.n i.val)) (state blocks i.val p) else 0
  have hRecorded (blocks : Fin rounds → Qubits W) :
      (∑ r : NativeArenaHistory (ScheduledHistoryReport P) (i.val+1), if count blocks r.1 = c ∧
        (x blocks).tag S right decode C₀ d κ L clip modes r = .testWin then bornWeight (state blocks (i.val+1) r) else 0) =
      ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, score (count blocks p) (state blocks i.val p) ((x blocks).coins S κ L i.val) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hCount : count blocks p = c
    · simp only [hCount,true_and,score,if_true]
      exact (x blocks).testWinMass S reference right P C₀ d κ L modes code clip anchor i p (state blocks i.val p)
        (hFit₀ ((x blocks).coins S κ L i.val)) (hFit₁ _)
    · simp only [hCount,false_and,score,if_false,Finset.sum_const_zero]
  have hScore (k : SourceCounters i.val modes.length d) (φ : QState (nativeSourceWidth P.n i.val)) :
      (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun tags => rspFairAverage fun equatorial =>
        rspFairAverage fun g => rspFairAverage fun e => score k φ ⟨keep,test,tags,equatorial,g,e⟩) =
      rate * (if k = c then sourceEffectValue (embedOp E (nativeSourceLiveCore P.n i.val)) φ else 0) := by
    by_cases hk : k = c
    · simp only [score,hk,if_true,rate]
      exact nativeSourceTestWin_freshScore S C₀ modes.length d bits κ L hC hd hdK
        (nativeSourceLiveCore P.n i.val) first second decode φ
    · simp [score,hk]
  calc
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) *
        score (count blocks p) (state blocks i.val p) ((x blocks).coins S κ L i.val) := by
      simp_rw [hRecorded,Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) * (rate * effect blocks p) := by
      apply Finset.sum_congr rfl
      intro p _
      have hAvg := sourceHistory_currentBlock_average S reference right P C₀ d κ L modes decode code clip anchor i z aux p score
      refine hAvg.trans (Finset.sum_congr rfl (fun blocks _ => ?_))
      exact congrArg ((∏ j, μ (blocks j)) * ·) (hScore (count blocks p) (state blocks i.val p))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro blocks _
      apply Finset.sum_congr rfl
      intro p _
      change (∏ j, μ (blocks j)) * (rate * effect blocks p) = rate * ((∏ j, μ (blocks j)) * effect blocks p)
      ring

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
