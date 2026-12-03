import Theorems.Lem_QSampVerif_RSPTagSchedule

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

def rspAttemptCoinWidth (S : QFHEScheme) (κ L bits : ℕ) : ℕ :=
  bits + (bits + 120) + tagSampleBits bits + 2 +
    S.genCoins κ L + S.encCoins κ (Question.frameWidth 9)

private def rspCoinField (raw : Str) (offset width : ℕ) : Qubits width :=
  fun i => raw.getD (offset + i.val) false

/-- Locate the six nonoverlapping fair-coin fields for one attempt. -/
def rspAttemptCoinsAt (S : QFHEScheme) (κ L bits attempt : ℕ) (raw : Str) : RSPAttemptCoins S κ L bits :=
  let start := attempt * rspAttemptCoinWidth S κ L bits
  let atTest := start + bits
  let atTag := atTest + (bits + 120)
  let atEquator := atTag + tagSampleBits bits
  let atKeygen := atEquator + 2
  let atEncrypt := atKeygen + S.genCoins κ L
  { keep := rspCoinField raw start bits
    test := rspCoinField raw atTest (bits + 120)
    tags := rspCoinField raw atTag (tagSampleBits bits)
    equatorial := rspCoinField raw atEquator 2
    keygen := rspCoinField raw atKeygen (S.genCoins κ L)
    encrypt := rspCoinField raw atEncrypt (S.encCoins κ (Question.frameWidth 9)) }

theorem rspAttemptCoinsAt_encrypt_index (S : QFHEScheme) (κ L bits attempt : ℕ) (raw : Str)
    (i : Fin (S.encCoins κ (Question.frameWidth 9))) :
    (rspAttemptCoinsAt S κ L bits attempt raw).encrypt i =
      raw.getD (attempt * rspAttemptCoinWidth S κ L bits +
        (bits + (bits + 120) + tagSampleBits bits + 2 + S.genCoins κ L) + i.val) false := by
  simp only [rspAttemptCoinsAt, rspCoinField, add_assoc]

/-- Extra private randomness after a complete source prefix leaves every one
of its attempt coins exactly the same. -/
theorem rspAttemptCoinsAt_append (S : QFHEScheme) (κ L bits N attempt : ℕ)
    (pre suffix : Str) (hLength : pre.length = N*rspAttemptCoinWidth S κ L bits) (hAttempt : attempt < N) :
    rspAttemptCoinsAt S κ L bits attempt (pre ++ suffix) = rspAttemptCoinsAt S κ L bits attempt pre := by
  have hFit : attempt*rspAttemptCoinWidth S κ L bits + rspAttemptCoinWidth S κ L bits ≤ pre.length := by
    rw [hLength,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hAttempt
  unfold rspAttemptCoinsAt rspCoinField
  dsimp only
  congr 1 <;> funext j <;> apply List.getD_append <;>
    have hj := j.isLt <;> unfold rspAttemptCoinWidth at hFit ⊢ <;> omega

/-- The fixed tape is exactly one independent block of multipurpose coins
per attempt. This equivalence keeps the same packing as the verifier. -/
def rspCoinTapeBlocks (N width : ℕ) : Qubits (N * width) ≃ (Fin N → Qubits width) where
  toFun tape attempt i := tape (finProdFinEquiv (attempt, i))
  invFun blocks i := blocks (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv tape := by
    funext i
    change tape (finProdFinEquiv (finProdFinEquiv.symm i)) = tape i
    rw [Equiv.apply_symm_apply]
  right_inv blocks := by
    funext attempt i
    change blocks (finProdFinEquiv.symm (finProdFinEquiv (attempt, i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (attempt, i))).2 = _
    rw [Equiv.symm_apply_apply]

theorem rspCoinTapeBlocks_sum (N width : ℕ) (f : Fin N → Qubits width → ℝ) :
    (∑ tape : Qubits (N * width), ∏ j, f j (rspCoinTapeBlocks N width tape j)) = ∏ j, ∑ coin, f j coin := by
  calc
    _ = ∑ blocks : Fin N → Qubits width, ∏ j, f j (blocks j) :=
      (rspCoinTapeBlocks N width).sum_comp _
    _ = _ := (Fintype.prod_sum f).symm

private theorem rspCoinField_read_block {N width w : ℕ} (tape : Qubits (N * width))
    (attempt : Fin N) (offset : ℕ) (hFit : offset + w ≤ width) :
    rspCoinField (List.ofFn tape) (attempt.val * width + offset) w =
      rspCoinField (List.ofFn (rspCoinTapeBlocks N width tape attempt)) offset w := by
  funext i
  let j : Fin width := ⟨offset + i.val, by have h := i.isLt; omega⟩
  let k := finProdFinEquiv (attempt, j)
  have hIndex : k.val = attempt.val * width + offset + i.val := by
    change offset + i.val + width * attempt.val = _
    ac_rfl
  unfold rspCoinField
  rw [← hIndex, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.getElem?_ofFn]
  rw [dif_pos k.isLt, dif_pos j.isLt]
  rfl

theorem rspAttemptCoinsAt_block (S : QFHEScheme) (κ L bits N : ℕ)
    (tape : Qubits (N * rspAttemptCoinWidth S κ L bits)) (attempt : Fin N) :
    rspAttemptCoinsAt S κ L bits attempt.val (List.ofFn tape) =
      rspAttemptCoinsAt S κ L bits 0 (List.ofFn (rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits) tape attempt)) := by
  let W := rspAttemptCoinWidth S κ L bits
  have hRead (offset w : ℕ) (hFit : offset + w ≤ W) := rspCoinField_read_block tape attempt offset hFit
  apply RSPAttemptCoins.ext <;> simp only [rspAttemptCoinsAt, Nat.zero_mul, zero_add, add_assoc]
  · simpa only [Nat.add_zero] using hRead 0 bits (by unfold W rspAttemptCoinWidth; omega)
  · exact hRead bits (bits + 120) (by unfold W rspAttemptCoinWidth; omega)
  · simpa only [add_assoc] using hRead (bits + (bits + 120)) (tagSampleBits bits) (by unfold W rspAttemptCoinWidth; omega)
  · simpa only [add_assoc] using hRead (bits + (bits + 120) + tagSampleBits bits) 2 (by unfold W rspAttemptCoinWidth; omega)
  · simpa only [add_assoc] using hRead (bits + (bits + 120) + tagSampleBits bits + 2) (S.genCoins κ L)
      (by unfold W rspAttemptCoinWidth; omega)
  · simpa only [add_assoc] using hRead (bits + (bits + 120) + tagSampleBits bits + 2 + S.genCoins κ L)
      (S.encCoins κ (Question.frameWidth 9)) (by unfold W rspAttemptCoinWidth; omega)

def rspCompletedReplies : List Str → List (Str × Str)
  | first :: second :: rest => (first, second) :: rspCompletedReplies rest
  | _ => []

theorem rspCompletedReplies_length (raw : List Str) : (rspCompletedReplies raw).length = raw.length / 2 := by
  match raw with
  | [] => rfl
  | [_] => simp [rspCompletedReplies]
  | _ :: _ :: rest =>
    simp only [rspCompletedReplies, List.length_cons, rspCompletedReplies_length rest]
    omega

def rspPrefixRows (S : QFHEScheme) (κ L bits : ℕ) (coins : Str) (raw : List Str) :
    List (RSPAttemptCoins S κ L bits × (Str × Str)) :=
  (rspCompletedReplies raw).zipIdx.map fun p => (rspAttemptCoinsAt S κ L bits p.2 coins, p.1)

/-- Recompute the private completed-attempt log from the original random
tape and the clipped transcript. No secret record is transmitted. -/
def rspVerifierPrefixLog (S : QFHEScheme) (κ L bits C₀ d : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) : RSPAttemptLog :=
  rspReplayAttempts decode C₀ d modes RSPAttemptLog.empty (rspPrefixRows S κ L bits coins raw)

theorem rspVerifierPrefixLog_count (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) :
    (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).attempts = raw.length / 2 := by
  simp only [rspVerifierPrefixLog, rspReplayAttempts_count, RSPAttemptLog.empty, zero_add,
    rspPrefixRows, List.length_map, List.length_zipIdx, rspCompletedReplies_length]

/-- The tag message tells the prover which attempt banks were retained.
The prescribed bases, outcomes and scores stay in the private log. -/
def rspVerifierTagMessage (r : ℕ) (log : RSPAttemptLog) : Str :=
  tup [unary r, tup (log.retained.reverse.map fun kept => unary kept.attempt)]

/-- The source-stage verifier message in the fixed round interaction. The
Bell question follows the last complete attempt. -/
def rspVerifierNext (S : QFHEScheme) (κ L bits C₀ d r : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) : Str :=
  let N := rspAttemptCount C₀ modes.length d
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
  if log.attempts < N then
    let p := rspAttemptCoinsAt S κ L bits log.attempts coins
    let request := rspAttemptRequest C₀ d modes log p
    if raw.length % 2 = 0 then rspAttemptFirstPacket request p else request.secondMessage
  else if raw.length = 2 * N ∧ rspAttemptChecks C₀ d modes.length log then rspVerifierTagMessage r log else []

/-- The exact Boolean decision after the source stage. It applies the
integer test-score check before the original private tag comparisons. -/
def rspVerifierAccepted (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r] (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) : Bool :=
  let N := rspAttemptCount C₀ modes.length d
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins (raw.take (2 * N))
  decide (raw.length = 2 * N + 1) && rspAttemptChecks C₀ d modes.length log &&
    rspTagReplyAccepted r log (raw.getD (2 * N) [])

theorem rspVerifierNext_first (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length / 2 < rspAttemptCount C₀ modes.length d) (hParity : raw.length % 2 = 0) :
    let state := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    let seed := rspAttemptCoinsAt S κ L bits (raw.length / 2) coins
    rspVerifierNext S κ L bits C₀ d r modes decode coins raw =
      rspAttemptFirstPacket (rspAttemptRequest C₀ d modes state seed) seed := by
  simp only [rspVerifierNext, rspVerifierPrefixLog_count, hRound, if_true, hParity]

theorem rspVerifierNext_second (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length / 2 < rspAttemptCount C₀ modes.length d) (hParity : raw.length % 2 = 1) :
    let state := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    let seed := rspAttemptCoinsAt S κ L bits (raw.length / 2) coins
    rspVerifierNext S κ L bits C₀ d r modes decode coins raw =
      (rspAttemptRequest C₀ d modes state seed).secondMessage := by
  simp only [rspVerifierNext, rspVerifierPrefixLog_count, hRound, if_true, hParity, Nat.one_ne_zero, if_false]

theorem rspVerifierNext_tag (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length = 2 * rspAttemptCount C₀ modes.length d) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    rspVerifierNext S κ L bits C₀ d r modes decode coins raw =
      if rspAttemptChecks C₀ d modes.length log then rspVerifierTagMessage r log else [] := by
  have hCount : ¬raw.length / 2 < rspAttemptCount C₀ modes.length d := by omega
  simp only [rspVerifierNext, rspVerifierPrefixLog_count]
  rw [if_neg hCount]
  simp only [hRound, true_and]

end QSampVerif.HNTest
