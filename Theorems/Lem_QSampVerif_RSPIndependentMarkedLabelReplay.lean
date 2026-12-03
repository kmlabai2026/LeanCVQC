import Theorems.Lem_QSampVerif_RSPIndependentMarkedRunCompiler
import Theorems.Lem_QSampVerif_RSPMarkedLabelHistory

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel

/-- The diagnosis reads the actual raw reply against the corrected
forced plaintext and its own encrypted public record. -/
def independentMarkedFirstLabel {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (A : RSPAttemptRequest) (reference : Question 9) (policy : SourceSubstitution SourceDefectFamily)
    (fresh : Fin 8 → Axis) (seed : RSPAttemptCoins S κ L bits) (raw : Str) : Str :=
  let sk := (S.gen κ L (List.ofFn seed.keygen)).1
  decode S sk ((independentMarkedFirstQuestion A reference policy fresh).fixedCode (Question.frameWidth 9))
    (independentMarkedFirstPacket A reference policy fresh seed) raw

theorem independentMarkedFirstQuestion_when_old_answer (A : RSPAttemptRequest) (reference : Question 9)
    (policy : SourceSubstitution SourceDefectFamily) (fresh : Fin 8 → Axis)
    (h : markedReconstructsLabel policy = false) :
    independentMarkedFirstQuestion A reference policy fresh = rspMarkedFirstQuestion A reference policy := by
  cases A with
  | test t => rfl
  | prepare W =>
    cases policy with
    | real => rfl
    | abort => rfl
    | ideal => cases h
    | paired f =>
      rcases f with ⟨⟨i,b⟩,p⟩
      cases i
      · rfl
      · cases h

/-- A forced family always exports its fresh reconstructed answer.
When an old decoded answer is exported, the old and the corrected
request have the same plaintext and physical packet. -/
theorem independentMarkedFinalLabel_eq {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (A : RSPAttemptRequest) (reference : Question 9) (policy : SourceSubstitution SourceDefectFamily)
    (fresh : Fin 8 → Axis) (seed : RSPAttemptCoins S κ L bits) (raw : Str) (new : Qubits 9) :
    rspMarkedFinalLabelCode policy (independentMarkedFirstLabel decode A reference policy fresh seed raw) new =
      rspMarkedFinalLabelCode policy (rspMarkedFirstLabel decode A reference policy seed raw) new := by
  by_cases h : markedReconstructsLabel policy = true
  · simp only [rspMarkedFinalLabelCode,h,if_true]
  · have hFalse : markedReconstructsLabel policy = false := Bool.eq_false_iff.mpr h
    have hQuestion := independentMarkedFirstQuestion_when_old_answer A reference policy fresh hFalse
    have hPacket : independentMarkedFirstPacket A reference policy fresh seed = rspMarkedFirstPacket A reference policy seed := by
      let keys := S.gen κ L (List.ofFn seed.keygen)
      change tup [keys.2,S.enc κ keys.1
        ((independentMarkedFirstQuestion A reference policy fresh).fixedCode (Question.frameWidth 9)) (List.ofFn seed.encrypt)] =
        tup [keys.2,S.enc κ keys.1 ((rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9)) (List.ofFn seed.encrypt)]
      rw [hQuestion]
    simp only [rspMarkedFinalLabelCode,hFalse,Bool.false_eq_true,if_false,independentMarkedFirstLabel,hQuestion,hPacket,
      rspMarkedFirstLabel]

/-- This is the actual verifier replay for a fixed marked attempt
using the separate fair auxiliary field. It exports the same
reconstructed-label interface as the original transcript replay. -/
def replayIndependentMarkedAttempt {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits) (fresh : Fin 8 → Axis) : RSPAttemptLog :=
  let A := rspAttemptRequest C₀ d modes log row.coins
  let label := match A with
    | .test _ => rspAttemptDecode decode A row.coins row.raw.1
    | .prepare _ => rspMarkedFinalLabelCode row.policy
        (independentMarkedFirstLabel decode A reference row.policy fresh row.coins row.raw.1) row.reconstructed
  rspRecordAttempt modes.length log A label row.raw.2

/-- Correcting the independent inner request does not change the
verifier's checked replay on fixed raw and reconstructed records,
including the private retained labels that feed later gates. -/
theorem replayIndependentMarkedAttempt_eq {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits) (fresh : Fin 8 → Axis) :
    replayIndependentMarkedAttempt decode C₀ d modes reference log row fresh =
      rspReplayMarkedAttempt decode C₀ d modes reference log row := by
  unfold replayIndependentMarkedAttempt rspReplayMarkedAttempt
  cases h : rspAttemptRequest C₀ d modes log row.coins with
  | test t => rfl
  | prepare W =>
    exact congrArg (fun label => rspRecordAttempt modes.length log (.prepare W) label row.raw.2)
      (independentMarkedFinalLabel_eq decode (.prepare W) reference row.policy fresh row.coins row.raw.1 row.reconstructed)

/-- The corrected forced-axis law therefore plugs into the original
chronological score and retained-axes computation for any malicious raw
transcript, without using fresh auxiliary labels as the outer request. -/
theorem replayIndependentMarkedAttempts_eq {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (rows : List (RSPMarkedAttemptRecord S κ L bits × (Fin 8 → Axis))) :
    rows.foldl (fun state row => replayIndependentMarkedAttempt decode C₀ d modes reference state row.1 row.2) log =
      rspReplayMarkedAttempts decode C₀ d modes reference log (rows.map Prod.fst) := by
  induction rows generalizing log with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.foldl_cons,List.map_cons,rspReplayMarkedAttempts]
    rw [replayIndependentMarkedAttempt_eq]
    exact ih _

end QSampVerif.HNTest
