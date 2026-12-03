import Theorems.Lem_QSampVerif_RSPMBQCCopyInput

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement

private def retainedModeCorrect (modes : List RSPComputationMode) (log : RSPAttemptLog) : Prop :=
  ∀ (i : ℕ) (record : RSPRetainedPreparation), log.retained.reverse[i]? = some record →
    ∃ choice : Fin 4, record.axes 0 = (modes.getD i .computational).axis choice

private theorem mode_replay_step {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (log : RSPAttemptLog) (r : RSPAttemptCoins S κ L bits)
    (word : Str × Str) (hBefore : retainedModeCorrect modes log) :
    retainedModeCorrect modes (rspReplayAttempt decode C₀ d modes log r word) := by
  unfold rspReplayAttempt rspAttemptRequest rspAttemptRequestAtCount
  split
  · simp only [rspRecordAttempt]
    by_cases hKeep : log.retained.length < modes.length
    · simp only [if_pos hKeep]
      intro i record hRecord
      change ((RSPRetainedPreparation.mk _ _ _) :: log.retained).reverse[i]? = some record at hRecord
      rw [List.reverse_cons] at hRecord
      by_cases hi : i < log.retained.length
      · rw [List.getElem?_append_left (by simpa using hi)] at hRecord
        exact hBefore i record hRecord
      · have hInside := (List.getElem?_eq_some_iff.mp hRecord).1
        simp only [List.length_append,List.length_reverse,List.length_singleton] at hInside
        have hI : i = log.retained.length := by omega
        rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi),List.length_reverse,hI,Nat.sub_self,List.getElem?_cons_zero] at hRecord
        have hR := Option.some.inj hRecord
        subst record
        exact ⟨bitsEquivFin 2 r.equatorial,by rw [hI]; rfl⟩
    · simp only [if_neg hKeep]
      exact hBefore
  · exact hBefore

private theorem mode_replay {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (log : RSPAttemptLog)
    (tr : List (RSPAttemptCoins S κ L bits × (Str × Str))) (hBefore : retainedModeCorrect modes log) :
    retainedModeCorrect modes (rspReplayAttempts decode C₀ d modes log tr) := by
  induction tr generalizing log with
  | nil => exact hBefore
  | cons row rest ih => exact ih _ (mode_replay_step decode C₀ d modes log row.1 row.2 hBefore)

/-- Every retained computation coordinate comes from the mode at its
chronological preparation ordinal, even when failed tests and extra
attempts intervene. -/
theorem rspVerifierPrefixLog_axis (S : QFHEScheme) (κ L bits C₀ d : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) (i : ℕ)
    (hi : i < (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).retained.length) :
    ∃ choice : Fin 4,
      ((rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).retained.reverse[i]'(by simpa using hi)).axes 0 =
        (modes.getD i .computational).axis choice := by
  have hEmpty : retainedModeCorrect modes RSPAttemptLog.empty := by
    intro j rec hRec
    simp [RSPAttemptLog.empty] at hRec
  have h := mode_replay decode C₀ d modes RSPAttemptLog.empty (rspPrefixRows S κ L bits coins raw) hEmpty
  exact h i _ (List.getElem?_eq_getElem (by simpa only [List.length_reverse,rspVerifierPrefixLog] using hi))

theorem rspRetained_mode_axis {r : ℕ} [NeZero r] (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (plans : List MBQCCopyPlan) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hM : mbqcPlanVertices plans ≤ r*r)
    (hKeep : r*r ≤ (rspVerifierPrefixLog S κ L bits C₀ d
      (rspPaddedModes d (rspCopyModes (plans.map MBQCCopyPlan.shape))) decode coins raw).retained.length)
    (i : Fin (mbqcPlanVertices plans)) :
    let modes := rspCopyModes (plans.map MBQCCopyPlan.shape)
    let log := rspVerifierPrefixLog S κ L bits C₀ d (rspPaddedModes d modes) decode coins raw
    ∃ choice : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
        (modes.getD i.val .computational).axis choice := by
  intro modes log
  have hi : i.val < log.retained.length := i.isLt.trans_le (hM.trans hKeep)
  obtain ⟨choice,h⟩ := rspVerifierPrefixLog_axis S κ L bits C₀ d (rspPaddedModes d modes) decode coins raw i.val hi
  have hLen : modes.length = mbqcPlanVertices plans := by
    rw [show modes = rspCopyModes (plans.map MBQCCopyPlan.shape) from rfl,mbqcSourceModes_width]
    simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hMode : (rspPaddedModes d modes).getD i.val .computational = modes.getD i.val .computational := by
    rw [rspPaddedModes,List.getD_eq_getElem?_getD,List.getElem?_append_left (hLen.symm ▸ i.isLt),← List.getD_eq_getElem?_getD]
  refine ⟨choice,?_⟩
  simp only [keptAtTagVertex,Equiv.apply_symm_apply,Fin.val_castLE]
  exact h.trans (congrArg (fun mode => mode.axis choice) hMode)

theorem rspRetained_mode_axis_of_modes {r : ℕ} [NeZero r] (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (plans : List MBQCCopyPlan) (modes : List RSPComputationMode)
    (hModes : modes = rspPaddedModes d (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) (hM : mbqcPlanVertices plans ≤ r*r)
    (hKeep : r*r ≤ (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).retained.length)
    (i : Fin (mbqcPlanVertices plans)) :
    ∃ choice : Fin 4,
      (keptAtTagVertex r (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw) hKeep
        ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
      ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice := by
  subst modes
  exact rspRetained_mode_axis S κ L bits C₀ d plans decode coins raw hM hKeep i

end QSampVerif.HNTest
