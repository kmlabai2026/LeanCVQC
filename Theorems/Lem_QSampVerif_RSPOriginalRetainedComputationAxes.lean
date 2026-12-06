import Theorems.Lem_QSampVerif_RSPVerifierPrefix

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private abbrev defaultRow : RSPRetainedPreparation := ⟨0,fun _ => Z,fun _ => false⟩

private def RetainedAxes (modes : List RSPComputationMode) (rows : List RSPRetainedPreparation) : Prop :=
  ∀ i < rows.length, ∃ c : Fin 4, (rows.getD i defaultRow).axes 0 = (modes.getD i .computational).axis c

private theorem retainedAxes_append (modes : List RSPComputationMode) (rows : List RSPRetainedPreparation)
    (row : RSPRetainedPreparation) (hRows : RetainedAxes modes rows) (c : Fin 4)
    (hNew : row.axes 0 = (modes.getD rows.length .computational).axis c) : RetainedAxes modes (rows++[row]) := by
  intro i hi
  by_cases h : i < rows.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_left h,← List.getD_eq_getElem?_getD]
    exact hRows i h
  · have he : i = rows.length := by simp only [List.length_append,List.length_singleton] at hi; omega
    subst i
    refine ⟨c,?_⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    exact hNew

private theorem rspReplayAttempt_retainedAxes {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (seed : RSPAttemptCoins S κ L bits) (reply : Str × Str)
    (hLog : RetainedAxes modes log.retained.reverse) :
    RetainedAxes modes (rspReplayAttempt decode C₀ d modes log seed reply).retained.reverse := by
  let choice := bitsEquivFin 2 seed.equatorial
  let axes := rspPreparationAxes (modes.getD log.retained.length .computational) choice (sampleRSPTagAxes bits seed.tags)
  unfold rspReplayAttempt rspAttemptRequest rspAttemptRequestAtCount
  by_cases hPrep : rspChoosePreparation C₀ modes.length d seed.keep = true
  · simp only [hPrep,if_true,rspRecordAttempt]
    by_cases hRoom : log.retained.length < modes.length
    · simp only [hRoom,if_true,List.reverse_cons]
      refine retainedAxes_append modes log.retained.reverse _ hLog choice ?_
      rw [List.length_reverse]
      change axes 0 = _
      rfl
    · simpa only [hRoom,if_false] using hLog
  · simpa only [hPrep,Bool.false_eq_true,if_false,rspRecordAttempt] using hLog

private theorem rspReplayAttempts_retainedAxes {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (rows : List (RSPAttemptCoins S κ L bits × (Str × Str))) (initial : RSPAttemptLog)
    (hInitial : RetainedAxes modes initial.retained.reverse) :
    RetainedAxes modes (rspReplayAttempts decode C₀ d modes initial rows).retained.reverse := by
  induction rows generalizing initial with
  | nil => exact hInitial
  | cons a rows ih =>
    exact ih (rspReplayAttempt decode C₀ d modes initial a.1 a.2)
      (rspReplayAttempt_retainedAxes decode C₀ d modes initial a.1 a.2 hInitial)

/-- Each retained computation qubit in the original verifier log used
exactly its scheduled mode. The original kept rank is independent of
the arbitrary prover replies, including malformed ones. -/
theorem rspVerifierPrefixLog_retainedComputationAxis (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    ∀ i : Fin log.retained.reverse.length, ∃ c : Fin 4,
      (log.retained.reverse.get i).axes 0 = (modes.getD i.val .computational).axis c := by
  intro log i
  have hAxis : RetainedAxes modes log.retained.reverse :=
    rspReplayAttempts_retainedAxes decode C₀ d modes (rspPrefixRows S κ L bits coins raw) .empty
      (fun i hi => (Nat.not_lt_zero i hi).elim)
  obtain ⟨c,hc⟩ := hAxis i.val i.isLt
  rw [List.getD_eq_getElem _ _ i.isLt] at hc
  exact ⟨c,hc⟩

end QSampVerif.HNTest
