import Theorems.Lem_QSampVerif_RSPMarkedLabelHistory
import Theorems.Lem_QSampVerif_NativeMarkedOperatorReplay
import Theorems.Lem_QSampVerif_NativeMarkedExtraction

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel HonestSourceEval

/-- The verifier's outer cap preserves exactly the ciphertext prefix used
by the source decoder, while the raw measured Kraus index stays intact. -/
theorem sourceFirstDecoder_take {S : QFHEScheme} (cap : ℕ) (sk code plaintext msg raw : Str)
    (hFit : (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap) :
    sourceFirstDecoder code S sk plaintext msg (raw.take cap) = sourceFirstDecoder code S sk plaintext msg raw := by
  unfold sourceFirstDecoder decodeFirstReply decodeFirstReport firstCiphertext
  rw [List.take_take, Nat.min_eq_left hFit]

theorem Trial.acceptsReport_second_take {n : ℕ} (t : Trial n) (cap : ℕ) (first second : Str)
    (hFit : t.second.answerBits ≤ cap) : t.acceptsReport first (second.take cap) = t.acceptsReport first second := by
  unfold Trial.acceptsReport
  rw [List.take_take, Nat.min_eq_left hFit]

def RSPMarkedAttemptRecord.clip {S : QFHEScheme} {κ L bits : ℕ} (row : RSPMarkedAttemptRecord S κ L bits) (cap : ℕ) :
    RSPMarkedAttemptRecord S κ L bits :=
  { row with raw := (row.raw.1.take cap, row.raw.2.take cap) }

/-- Clipping the public reports in their real verifier view preserves the
entire marked log when the cap covers the actual consumed answer fields. -/
theorem rspReplayMarkedAttempt_clip {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d cap : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (code : Str) (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits)
    (hFirst : let req := rspAttemptRequest C₀ d modes log row.coins
      let msg := rspMarkedFirstPacket req reference row.policy row.coins
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap)
    (hSecond : match rspAttemptRequest C₀ d modes log row.coins with
      | .test trial => trial.second.answerBits ≤ cap
      | .prepare _ => True) :
    rspReplayMarkedAttempt (sourceFirstDecoder code) C₀ d modes reference log (row.clip cap) =
      rspReplayMarkedAttempt (sourceFirstDecoder code) C₀ d modes reference log row := by
  let req := rspAttemptRequest C₀ d modes log row.coins
  change rspReplayMarkedAttempt (sourceFirstDecoder code) C₀ d modes reference log (row.clip cap) = _
  simp only [rspReplayMarkedAttempt, RSPMarkedAttemptRecord.clip]
  change rspRecordAttempt modes.length log req (match req with
    | .test _ => rspAttemptDecode (sourceFirstDecoder code) req row.coins (row.raw.1.take cap)
    | .prepare _ => rspMarkedFinalLabelCode row.policy
        (rspMarkedFirstLabel (sourceFirstDecoder code) req reference row.policy row.coins (row.raw.1.take cap)) row.reconstructed)
    (row.raw.2.take cap) = _
  cases hReq : req with
  | test trial =>
    have h₁ : rspAttemptDecode (sourceFirstDecoder code) (.test trial) row.coins (row.raw.1.take cap) =
        rspAttemptDecode (sourceFirstDecoder code) (.test trial) row.coins row.raw.1 := by
      have hBound := hFirst
      change (S.eval (packetEvaluationKey (rspMarkedFirstPacket req reference row.policy row.coins)) code
        (packetCiphertext (rspMarkedFirstPacket req reference row.policy row.coins))).outW.length ≤ cap at hBound
      rw [hReq] at hBound
      exact sourceFirstDecoder_take cap _ _ [] _ _ hBound
    have h₂ : trial.second.answerBits ≤ cap := by simpa only [req, hReq] using hSecond
    have hCase : rspAttemptRequest C₀ d modes log row.coins = .test trial := hReq
    simp only [hCase, h₁, rspRecordAttempt, Trial.acceptsReport_second_take trial cap _ _ h₂]
  | prepare axes =>
    have h₁ : rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference row.policy row.coins (row.raw.1.take cap) =
        rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference row.policy row.coins row.raw.1 := by
      have hBound := hFirst
      change (S.eval (packetEvaluationKey (rspMarkedFirstPacket req reference row.policy row.coins)) code
        (packetCiphertext (rspMarkedFirstPacket req reference row.policy row.coins))).outW.length ≤ cap at hBound
      rw [hReq] at hBound
      exact sourceFirstDecoder_take cap _ _ [] _ _ hBound
    have hCase : rspAttemptRequest C₀ d modes log row.coins = .prepare axes := hReq
    simp only [hCase, h₁, rspRecordAttempt]

/-- The original clipping convention preserves the chronological marked log
when the physical cap covers every consumed field at every attempt. -/
theorem rspReplayMarkedAttempts_clip {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d cap : ℕ) (modes : List RSPComputationMode) (reference : Question 9) (code : Str)
    (log : RSPAttemptLog) (rows : List (RSPMarkedAttemptRecord S κ L bits))
    (hFirst : ∀ row ∈ rows, ∀ prior : RSPAttemptLog,
      let req := rspAttemptRequest C₀ d modes prior row.coins
      let msg := rspMarkedFirstPacket req reference row.policy row.coins
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap)
    (hSecond : ∀ row ∈ rows, ∀ prior : RSPAttemptLog,
      match rspAttemptRequest C₀ d modes prior row.coins with
      | .test trial => trial.second.answerBits ≤ cap
      | .prepare _ => True) :
    rspReplayMarkedAttempts (sourceFirstDecoder code) C₀ d modes reference log (rows.map (fun row => row.clip cap)) =
      rspReplayMarkedAttempts (sourceFirstDecoder code) C₀ d modes reference log rows := by
  induction rows generalizing log with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons, rspReplayMarkedAttempts, List.foldl_cons]
    rw [rspReplayMarkedAttempt_clip C₀ d cap modes reference code log row
      (hFirst row List.mem_cons_self log) (hSecond row List.mem_cons_self log)]
    exact ih _ (fun r hr log' => hFirst r (List.mem_cons_of_mem _ hr) log')
      (fun r hr log' => hSecond r (List.mem_cons_of_mem _ hr) log')

/-- The decoded label supplied to the physical G/B selector on a clipped
forced-family reply is exactly the label of its unmodified Kraus record. -/
theorem rspMarkedFirstLabel_clip_sourceRecord {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (axes : Fin 9 → Axis) (family : SourceDefectFamily) (reference : Question 9)
    (code : Str) (seed : RSPAttemptCoins S κ L bits) (raw : Qubits first.outW.length) (cap : ℕ)
    (hFit : let msg := rspMarkedFirstPacket (.prepare axes) reference (.paired family) seed
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap) :
    let measured := markedPreparationAxes (markedPreparationChoice (.paired family)) axes
    markedDefectLabels (rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference (.paired family) seed
      ((List.ofFn raw).take cap)) =
      preparationBits (oldSourceLabel S κ L first measured (sourceFirstDecoder code) (seed.keygen, seed.encrypt, raw)) := by
  have hSame : rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference (.paired family) seed
      ((List.ofFn raw).take cap) = rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference (.paired family) seed (List.ofFn raw) :=
    sourceFirstDecoder_take cap _ _ [] _ _ hFit
  rw [hSame]
  exact congrArg markedDefectLabels (rspMarkedFirstLabel_eq_sourceRecord first axes family reference (sourceFirstDecoder code) seed raw)

end QSampVerif.HNTest
