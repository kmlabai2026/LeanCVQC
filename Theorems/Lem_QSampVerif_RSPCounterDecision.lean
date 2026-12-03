import Theorems.Lem_QSampVerif_RSPCounterRuntime
import Theorems.Lem_QSampVerif_RSPScoreComplexity

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

private theorem rspCounterDecision_program : HasProgram (fun a : Fin 6 → ℕ =>
    (decide (a 1 ≤ a 3) && rspScoreAccepted (a 0) (a 1) (a 2) (a 4) (a 5)).toNat) := by
  obtain ⟨run, hRun, hr⟩ := rspScoreDecisionOfCounts_polytime
  have raw : HasProgram (fun a : Fin 5 → ℕ => (rspScoreDecisionOfCounts (a 0) (a 1) (a 2) (a 3) (a 4)).toNat) := by
    refine ⟨run, hRun, fun a => ?_⟩
    exact hr (a 0) (a 1) (a 2) (a 3) (a 4)
  let constants : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0, fun a => a 1, fun a => a 2]
  have hc (i : Fin 3) : HasProgram (constants i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  let args : Fin 5 → (Fin 6 → ℕ) → ℕ :=
    ![fun a => rspCalibrationNumerator (a 0) (a 1) (a 2),
      fun a => rspAttemptCount (a 0) (a 1) (a 2), fun a => a 2, fun a => a 4, fun a => a 5]
  have hArgs (j : Fin 5) : HasProgram (args j) := by
    fin_cases j
    · exact reindex rspCalibrationNumerator_program constants hc
    · exact reindex rspAttemptCount_program constants hc
    · exact argument 2
    · exact argument 4
    · exact argument 5
  have hScore : HasProgram (fun a : Fin 6 → ℕ => (rspScoreAccepted (a 0) (a 1) (a 2) (a 4) (a 5)).toNat) :=
    reindex raw args hArgs
  have h := ifLt (argument (3 : Fin 6)) (argument 1) (constant 0) hScore
  convert h using 1
  funext a
  by_cases ht : a 3 < a 1
  · simp [ht, Nat.not_le_of_gt ht]
  · simp [ht, Nat.le_of_not_gt ht]

/-- Evaluate the source score and kept-count predicates from the
trusted summary, after the original source replies have been decoded. -/
theorem rspLoggedAttemptChecks_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (C₀ d K : ℕ) (log : RSPAttemptLog),
      f (tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins]) =
        unary (rspAttemptChecks C₀ d K log).toNat := by
  obtain ⟨f,hTime,hf⟩ := rspCounterDecision_program
  refine ⟨f,hTime,?_⟩
  intro C₀ d K log
  exact hf ![C₀,K,d,log.retained.length,log.tests,log.wins]

/-- Apply the published score and kept-count checks using their exact
polynomial-time computation on the original verifier view. -/
theorem rspVerifierCounterChecks_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
        f (rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)) =
          unary (rspAttemptChecks C₀ d modes.length log).toNat := by
  obtain ⟨count, hCount, hc⟩ := rspVerifierCounters_polytime hS
  obtain ⟨compare, hCompare, hq⟩ := rspCounterDecision_program
  obtain ⟨outer, hOuter, hO⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨header, hHeader, hH⟩ := tupField_polytime (0 : Fin 4)
  choose getParameters hGetParameters hp using (fun j : Fin 7 => tupField_polytime j)
  choose getCounters hGetCounters hn using (fun j : Fin 3 => tupField_polytime j)
  let parameter (j : Fin 7) := getParameters j ∘ header ∘ outer
  let counter (j : Fin 3) := getCounters j ∘ count
  have hParameter (j : Fin 7) : PolyTimeComputable (parameter j) := (hGetParameters j).comp (hHeader.comp hOuter)
  have hCounter (j : Fin 3) : PolyTimeComputable (counter j) := (hGetCounters j).comp hCount
  let args (w : Str) := tup [parameter 0 w, parameter 1 w, parameter 2 w, counter 0 w, counter 1 w, counter 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [parameter 0, parameter 1, parameter 2, counter 0, counter 1, counter 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hParameter 0
    · exact hParameter 1
    · exact hParameter 2
    · exact hCounter 0
    · exact hCounter 1
    · exact hCounter 2
  refine ⟨compare ∘ args, hCompare.comp hArgs, ?_⟩
  intro V input tr C₀ d κ L bits modes tape code hC hd hdK
  let n := tr.length / 2
  let K := modes.length
  let view := V.view input tape tr
  let w := rspVerifierCounterInput C₀ d κ L bits n modes tape code view
  let p : Fin 7 → Str := ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  let headerWord := tup [rspReplayHeader C₀ K d κ L bits tape, rspModeWord modes, code, view]
  let raw := tr.map fun x => x.2.take (V.msgBound input)
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
  have hLength : raw.length / 2 = n := by simp [raw, n]
  have hLog : log = rspIndexedLog (sourceFirstDecoder code) C₀ d modes
      (fun i => rspAttemptCoinsAt S κ L bits i tape) (fun i => (rspCompletedReplies raw).getD i ([], [])) n := by
    unfold log
    rw [rspVerifierPrefixLog_eq_indexed, hLength]
  have hGet (j : Fin 7) : parameter j w = p j := by
    dsimp only [parameter, Function.comp_apply]
    rw [show outer w = headerWord from hO ![headerWord, unary n]]
    rw [show header headerWord = rspReplayHeader C₀ K d κ L bits tape from
      hH ![rspReplayHeader C₀ K d κ L bits tape, rspModeWord modes, code, view]]
    exact hp j p
  have hCounted : count w = tup [unary log.retained.length, unary log.tests, unary log.wins] := by
    rw [hc V input tr C₀ d κ L bits n modes tape code le_rfl hC hd hdK, ← hLog]
  let counts : Fin 3 → Str := ![unary log.retained.length, unary log.tests, unary log.wins]
  have hGetCount (j : Fin 3) : counter j w = counts j := by
    dsimp only [counter, Function.comp_apply]
    rw [hCounted]
    exact hn j counts
  change compare (args w) = _
  simp only [args, hGet, hGetCount]
  exact hq ![C₀,K,d,log.retained.length,log.tests,log.wins]

end QSampVerif.HNTest
