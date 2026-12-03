import Theorems.Lem_QSampVerif_RSPVerifierPrefix

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity

private theorem rspCompletedReplies_takeEven (raw : List Str) (n : ℕ) :
    rspCompletedReplies (raw.take (2*n)) = (rspCompletedReplies raw).take n := by
  induction n generalizing raw with
  | zero => rfl
  | succ n ih =>
    cases raw with
    | nil => rfl
    | cons first rest =>
      cases rest with
      | nil =>
        rw [show 2*(n+1) = 2*n+1+1 by omega]
        simp [rspCompletedReplies]
      | cons second rest =>
        rw [show 2*(n+1) = 2*n+1+1 by omega]
        simp only [List.take_succ_cons,rspCompletedReplies,ih]

/-- The terminal Bell report occupies the unpaired reply position, so
the replay after it retains exactly the same source descriptions. -/
theorem rspVerifierPrefixLog_takeBeforeTag (S : QFHEScheme) (κ L bits C₀ d : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) (n : ℕ) (hLen : raw.length ≤ 2*n+1) :
    rspVerifierPrefixLog S κ L bits C₀ d modes decode coins (raw.take (2*n)) =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw := by
  have hPairs : (rspCompletedReplies raw).length ≤ n := by rw [rspCompletedReplies_length]; omega
  simp only [rspVerifierPrefixLog,rspPrefixRows,rspCompletedReplies_takeEven,List.take_of_length_le hPairs]

/-- Acceptance certifies a full retained bank, including when the same
physical source prefix is used for reconstructing later MBQC keys. -/
theorem rspVerifierAccepted_fullRetained (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (h : rspVerifierAccepted S κ L bits C₀ d r modes decode coins raw = true) :
    (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).retained.length = modes.length := by
  unfold rspVerifierAccepted at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,rspAttemptChecks] at h
  have hp := h.1.2.1
  have hLen := h.1.1
  rw [rspVerifierPrefixLog_takeBeforeTag S κ L bits C₀ d modes decode coins raw (rspAttemptCount C₀ modes.length d) hLen.le] at hp
  have hBound := (rspReplayAttempts_invariants decode C₀ d modes RSPAttemptLog.empty
    (rspPrefixRows S κ L bits coins raw) (by simp [RSPAttemptLog.empty]) (by decide) (by decide)).1
  exact le_antisymm hBound hp

end QSampVerif.HNTest
