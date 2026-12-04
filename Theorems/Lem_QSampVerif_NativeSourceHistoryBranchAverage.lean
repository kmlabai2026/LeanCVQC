import Theorems.Lem_QSampVerif_NativeSourceHistoryFailureAverage

set_option autoImplicit false
set_option maxRecDepth 10400
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped BigOperators Classical

noncomputable def NativeSourceHistoryInputs.massWeight {rounds bits t : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (code : Str)
    (clip : ℕ) (anchor : Fin rounds → Fin 9) (c : SourceCounters t modes.length d)
    (x : NativeSourceHistoryInputs rounds modes.length bits) : ℝ :=
  ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t,
    if x.counters S right decode C₀ d κ L clip modes p = c then
      bornWeight (nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t p) else 0

/-- Conditioning on a recorded counter leaves the original next
test/keep choice with exactly its own dyadic probability. -/
theorem sourceHistory_branch_average {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (code : Str) (clip : ℕ)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (anchor : Fin rounds → Fin 9) (i : Fin rounds) (z : Fin modes.length → Bool × Option SourceDefectFamily)
    (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) (c : SourceCounters i.val modes.length d) (b : Bool) :
    let W := rspAttemptCoinWidth S κ L bits
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let x := fun blocks => sourceHistoryOfBlocks S κ L blocks z aux
    let q := (rspKeepThreshold C₀ modes.length d bits : ℝ)/(2 : ℝ)^bits
    (∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) *
        (x blocks).branchWeight S reference right P C₀ d κ L modes decode code clip anchor c b) =
      (if b then q else 1-q) * ∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) *
        (x blocks).massWeight S reference right P C₀ d κ L modes decode code clip anchor c := by
  intro W μ x q
  let count (blocks : Fin rounds → Qubits W) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :=
    (x blocks).counters S right decode C₀ d κ L clip modes p
  let state (blocks : Fin rounds → Qubits W) := nativeArenaHistoryKet
    ((x blocks).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) i.val
  let score (k : SourceCounters i.val modes.length d) (φ : QState (nativeSourceWidth P.n i.val)) (coin : RSPAttemptCoins S κ L bits) :=
    if k = c ∧ rspChoosePreparation C₀ modes.length d coin.keep = b then bornWeight φ else 0
  let rate := if b then q else 1-q
  let value (blocks : Fin rounds → Qubits W) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :=
    if count blocks p = c then bornWeight (state blocks p) else 0
  have hScore (k : SourceCounters i.val modes.length d) (φ : QState (nativeSourceWidth P.n i.val)) :
      (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun tags => rspFairAverage fun equatorial =>
        rspFairAverage fun g => rspFairAverage fun e => score k φ ⟨keep,test,tags,equatorial,g,e⟩) =
      rate * (if k = c then bornWeight φ else 0) := by
    by_cases hk : k = c
    · cases b
      · simp only [score,hk,true_and,rspFairAverage_const,if_true,rate,Bool.false_eq_true,if_false]
        have he (keep : Qubits bits) : (if rspChoosePreparation C₀ modes.length d keep = false then bornWeight φ else 0) =
            (if rspChoosePreparation C₀ modes.length d keep then 0 else bornWeight φ) := by
          cases rspChoosePreparation C₀ modes.length d keep <;> simp
        simp_rw [he]
        exact rspChoosePreparation_testAverage C₀ modes.length d bits hC hd hdK _
      · simp only [score,hk,true_and,rspFairAverage_const,if_true,rate]
        exact rspChoosePreparation_keepAverage C₀ modes.length d bits hC hd hdK _
    · simp [score,hk]
  calc
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) *
        score (count blocks p) (state blocks p) ((x blocks).coins S κ L i.val) := by
      simp only [NativeSourceHistoryInputs.branchWeight,Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ blocks : Fin rounds → Qubits W,
        (∏ j, μ (blocks j)) * (rate * value blocks p) := by
      apply Finset.sum_congr rfl
      intro p _
      have hAvg := sourceHistory_currentBlock_average S reference right P C₀ d κ L modes decode code clip anchor i z aux p score
      refine hAvg.trans (Finset.sum_congr rfl (fun blocks _ => ?_))
      exact congrArg ((∏ j, μ (blocks j)) * ·) (hScore (count blocks p) (state blocks p))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [NativeSourceHistoryInputs.massWeight,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro blocks _
      apply Finset.sum_congr rfl
      intro p _
      change (∏ j, μ (blocks j)) * (rate * value blocks p) = rate * ((∏ j, μ (blocks j)) * value blocks p)
      ring

/-- The actual counter-tag totals have the original next keep/test law
once the protected branch event is transported to the preceding state. -/
theorem nativeSourceRecordedBranch_eq_mass {A : Type*} [Fintype A] {rounds bits width : ℕ} (S : QFHEScheme)
    (reference : Question 9) (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (code : Str) (clip : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (anchor : Fin rounds → Fin 9) (i : Fin rounds) (c : SourceCounters i.val modes.length d)
    (X : NativeMarkedCounterTrajectory width modes.length d) (seed : A → NativeSourceHistoryInputs rounds modes.length bits) (w : ℝ)
    (b : Bool) :
    let K := modes.length
    let original := rounds*rspAttemptCoinWidth S κ L bits
    let q := (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits
    let F := NativeSourceHistoryInputs.branchWeight S reference right P C₀ d κ L modes decode code clip anchor c b
    let G := NativeSourceHistoryInputs.massWeight S reference right P C₀ d κ L modes decode code clip anchor c
    (∀ H : NativeSourceHistoryInputs rounds K bits → ℝ,
      w * (∑ a, H (seed a)) = rspFairAverage fun s : Qubits (protectedWidth original rounds bits) =>
        ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) *
          H (NativeSourceHistoryInputs.ofBlocks (List.ofFn (sourceProtectedCoinBlocks original rounds bits s).1)
            (sourceTapeOfEntries z) (sourceProtectedCoinBlocks original rounds bits s).2)) →
    (if b then X.tagMass i.val c .keep + X.tagMass i.val c .keepFailure else X.tagMass i.val c .testLoss + X.tagMass i.val c .testWin) =
      w * (∑ a, F (seed a)) →
    X.mass i.val c = w * (∑ a, G (seed a)) →
    (if b then X.tagMass i.val c .keep + X.tagMass i.val c .keepFailure else X.tagMass i.val c .testLoss + X.tagMass i.val c .testWin) =
      X.mass i.val c * (if b then q else 1-q) := by
  intro K original q F G hSeed hTag hMass
  rw [hTag,hMass,mul_comm (w * _)]
  exact sourceHistoryInputs_liftRate S κ L d seed w _ F G hSeed
    (fun aux z => sourceHistory_branch_average S reference right P C₀ d κ L modes decode code clip hC hd hdK anchor i z aux c b)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
