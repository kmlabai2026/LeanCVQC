import Theorems.Lem_QSampVerif_RSPVerifierPrefix

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Retained attempt indices are a function of the private branch coins.
Neither the encrypted first reply nor the second reply influences the order. -/
def rspKeptIndices (choose : ℕ → Bool) (K attempts : ℕ) : List ℕ :=
  ((List.range attempts).filter choose).take K

theorem rspKeptIndices_count (choose : ℕ → Bool) (K attempts : ℕ) :
    (rspKeptIndices choose K attempts).length = min K ((List.range attempts).filter choose).length :=
  List.length_take

theorem rspKeptIndices_succ (choose : ℕ → Bool) (K i : ℕ) :
    rspKeptIndices choose K (i+1) =
      if choose i && decide ((rspKeptIndices choose K i).length < K) then
        rspKeptIndices choose K i ++ [i] else rspKeptIndices choose K i := by
  unfold rspKeptIndices
  rw [List.range_succ, List.filter_append]
  cases h : choose i
  · simp [h]
  · simp only [List.filter_cons, h, if_true, List.filter_nil, Bool.true_and,
      decide_eq_true_eq, List.length_take]
    let kept := (List.range i).filter choose
    change (kept ++ [i]).take K = if min K kept.length < K then kept.take K ++ [i] else kept.take K
    by_cases hSize : kept.length < K
    · have hMin : min K kept.length < K := by rw [min_eq_right hSize.le]; exact hSize
      have hOne : [i].length ≤ K - kept.length := by simp; omega
      rw [if_pos hMin, List.take_append, List.take_of_length_le hOne]
    · have hBound := Nat.le_of_not_gt hSize
      simp [min_eq_left hBound, List.take_append_of_le_length hBound]

variable {S : QFHEScheme} {κ L bits : ℕ}

def rspIndexedChoice (C₀ K d : ℕ) (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) : Bool :=
  rspChoosePreparation C₀ K d (coins i).keep

/-- The query at an attempt depends only on the supplied seed and the
count of preceding retained indices. -/
def rspIndexedRequest (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) : RSPAttemptRequest :=
  rspAttemptRequestAtCount C₀ d modes
    (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length (coins i)

def rspIndexedWin (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) : Bool :=
  match rspIndexedRequest C₀ d modes coins i with
  | .test trial => trial.acceptsReport
      (rspAttemptDecode decode (.test trial) (coins i) (reply i).1) (reply i).2
  | .prepare _ => false

def rspIndexedRetained (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) : RSPRetainedPreparation :=
  let request := rspIndexedRequest C₀ d modes coins i
  let axes := match request with
    | .prepare axes => axes
    | .test _ => fun _ => Z
  let label := rspAttemptDecode decode request (coins i) (reply i).1
  ⟨i, axes, fun j => label.getD j.val false⟩

/-- The same replay expressed as independent indexed computations and
counts. In particular the work for each reply need not retain old replies. -/
def rspIndexedLog (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (attempts : ℕ) : RSPAttemptLog :=
  let choose := rspIndexedChoice C₀ modes.length d coins
  { attempts := attempts
    tests := ((List.range attempts).filter (fun i => !(choose i))).length
    wins := ((List.range attempts).filter (rspIndexedWin decode C₀ d modes coins reply)).length
    retained := ((rspKeptIndices choose modes.length attempts).map
      (rspIndexedRetained decode C₀ d modes coins reply)).reverse }

private theorem filterLength_succ (f : ℕ → Bool) (n : ℕ) :
    ((List.range (n+1)).filter f).length = ((List.range n).filter f).length + (f n).toNat := by
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [h]

theorem rspIndexedLog_succ (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) :
    rspIndexedLog decode C₀ d modes coins reply (i+1) =
      rspReplayAttempt decode C₀ d modes (rspIndexedLog decode C₀ d modes coins reply i) (coins i) (reply i) := by
  let choose := rspIndexedChoice C₀ modes.length d coins
  let kept := rspKeptIndices choose modes.length i
  let state := rspIndexedLog decode C₀ d modes coins reply i
  have hCount : state.retained.length = kept.length := by simp [state, rspIndexedLog, kept, choose]
  have hRequest : rspAttemptRequest C₀ d modes state (coins i) = rspIndexedRequest C₀ d modes coins i := by
    change rspAttemptRequestAtCount C₀ d modes state.retained.length (coins i) =
      rspAttemptRequestAtCount C₀ d modes kept.length (coins i)
    rw [hCount]
  change rspIndexedLog decode C₀ d modes coins reply (i+1) = rspReplayAttempt decode C₀ d modes state (coins i) (reply i)
  unfold rspReplayAttempt
  rw [hRequest]
  cases h : choose i
  · let trial := sourceTrial (sampleSourceCoins (bits+120) (coins i).test)
    have hChoice : rspIndexedChoice C₀ modes.length d coins i = false := h
    have hTest : rspIndexedRequest C₀ d modes coins i = .test trial := by
      have ht : rspChoosePreparation C₀ modes.length d (coins i).keep = false := hChoice
      simp only [rspIndexedRequest, rspAttemptRequestAtCount, ht, Bool.false_eq_true, if_false, trial]
    rw [hTest]
    have hWin : rspIndexedWin decode C₀ d modes coins reply i =
        trial.acceptsReport (rspAttemptDecode decode (.test trial) (coins i) (reply i).1) (reply i).2 := by
      unfold rspIndexedWin
      rw [hTest]
    simp only [rspRecordAttempt, state, rspIndexedLog, filterLength_succ, rspKeptIndices_succ, hChoice,
      Bool.false_and, Bool.false_eq_true, if_false, Bool.not_false, Bool.toNat_true, hWin]
  · let axes := rspPreparationAxes (modes.getD kept.length .computational)
      (bitsEquivFin 2 (coins i).equatorial) (sampleRSPTagAxes bits (coins i).tags)
    have hChoice : rspIndexedChoice C₀ modes.length d coins i = true := h
    have hPrep : rspIndexedRequest C₀ d modes coins i = .prepare axes := by
      have ht : rspChoosePreparation C₀ modes.length d (coins i).keep = true := hChoice
      simp only [rspIndexedRequest, rspAttemptRequestAtCount, ht, if_true, axes, kept, choose]
    rw [hPrep]
    have hWin : rspIndexedWin decode C₀ d modes coins reply i = false := by
      unfold rspIndexedWin
      rw [hPrep]
    have hRetained : rspIndexedRetained decode C₀ d modes coins reply i =
        ⟨i, axes, fun j => (rspAttemptDecode decode (.prepare axes) (coins i) (reply i).1).getD j.val false⟩ := by
      unfold rspIndexedRetained
      rw [hPrep]
    simp only [rspRecordAttempt, state, rspIndexedLog, filterLength_succ, rspKeptIndices_succ, hChoice,
      Bool.true_and, decide_eq_true_eq, Bool.not_true, Bool.toNat_false, Nat.add_zero, hWin,
      List.length_reverse, List.length_map]
    by_cases hKeep : (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length < modes.length
    · simp only [hKeep, if_true, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, hRetained]
    · simp only [hKeep, if_false]

/-- Equivalence to the original state-threaded replay for every sequence of
coins and replies. -/
theorem rspIndexedLog_eq_replay (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (attempts : ℕ) :
    rspIndexedLog decode C₀ d modes coins reply attempts =
      rspReplayAttempts decode C₀ d modes RSPAttemptLog.empty
        ((List.range attempts).map fun i => (coins i, reply i)) := by
  induction attempts with
  | zero => simp [rspIndexedLog, rspReplayAttempts, rspKeptIndices, RSPAttemptLog.empty]
  | succ i ih =>
    rw [rspIndexedLog_succ, ih, List.range_succ, List.map_append]
    simp only [rspReplayAttempts, List.map_cons, List.map_nil, List.foldl_concat]

/-- The completed-attempt log used verbatim by the verifier can be computed
by indexed rows. The final incomplete reply pair is ignored in both views. -/
theorem rspVerifierPrefixLog_eq_indexed (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) :
    rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw =
      rspIndexedLog decode C₀ d modes (fun i => rspAttemptCoinsAt S κ L bits i tape)
        (fun i => (rspCompletedReplies raw).getD i ([], [])) (raw.length / 2) := by
  rw [rspIndexedLog_eq_replay, rspVerifierPrefixLog, ← rspCompletedReplies_length]
  congr 1
  unfold rspPrefixRows
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    let replies := rspCompletedReplies raw
    have hi : i < replies.length := by simpa [replies] using h₁
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_range]
    rw [List.getD_eq_getElem replies _ hi]

end QSampVerif.HNTest
