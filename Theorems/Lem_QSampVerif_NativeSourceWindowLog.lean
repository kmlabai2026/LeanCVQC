import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows
import Theorems.Lem_QSampVerif_RSPIndependentMarkedLabelReplay

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The recorded real or marked transcript determines exactly the original
verification log. The test bit and retained label are private inputs to
this replay rather than outgoing prover messages. -/
def nativeSourceWindowLogStep (K : ℕ) (state : RSPAttemptLog) (req : RSPAttemptRequest)
    (record : NativeSourcePublicRecord) : RSPAttemptLog :=
  match req with
  | .test _ =>
    { state with
      attempts := state.attempts + 1
      tests := state.tests + 1
      wins := state.wins + (record.2.2 0).toNat }
  | .prepare _ => rspRecordAttempt K state req (List.ofFn record.2.2) []

private theorem listOfRawBits_getD {k : ℕ} (r : Qubits k) (i : Fin k) :
    (List.ofFn r).getD i.val false = r i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt]
  rfl

/-- On an original test the recorded verdict is the exact decrypted
first answer and actual second raw answer check. -/
theorem nativeSourceWindowLogStep_test {S : QFHEScheme} {κ L bits n : ℕ}
    (first second : RoundStep n) (decode : RSPFirstDecoder) (K : ℕ) (state : RSPAttemptLog)
    (trial : Trial 9) (seed : RSPAttemptCoins S κ L bits) (a : Qubits first.outW.length) (b : Qubits second.outW.length) :
    nativeSourceWindowLogStep K state (.test trial)
      (nativeUnretainedPublicRecord S κ L first second decode (.test trial) ((seed.keygen,seed.encrypt,a),b)) =
    rspRecordAttempt K state (.test trial) (rspAttemptDecode decode (.test trial) seed (List.ofFn a)) (List.ofFn b) := by
  rw [rspAttemptDecode_eq_original]
  rfl

/-- The only extra preparation attempts are surplus once the retained
bank is full. Their original two physical responses remain in the history,
while the verifier's original replay leaves the retained bank intact. -/
theorem nativeSourceWindowLogStep_surplus (K : ℕ) (state : RSPAttemptLog)
    (axes : SourceAxisRequest) (record : NativeSourcePublicRecord) (decoded second : Str)
    (hFull : K ≤ state.retained.length) :
    nativeSourceWindowLogStep K state (.prepare axes) record =
      rspRecordAttempt K state (.prepare axes) decoded second := by
  simp only [nativeSourceWindowLogStep,rspRecordAttempt,if_neg (Nat.not_lt.mpr hFull)]

/-- A retained real record exports exactly the original decrypted source
label, with the original protocol's zero padding if the reply was short. -/
theorem nativeSourceWindowLogStep_realPrepare {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (decode : RSPFirstDecoder) (K : ℕ) (state : RSPAttemptLog)
    (axes : SourceAxisRequest) (seed : RSPAttemptCoins S κ L bits)
    (raw : Qubits first.outW.length) (second : Str) :
    let packet := rspAttemptFirstPacket (.prepare axes) seed
    let v := preparationBits (oldSourceLabel S κ L first axes decode (seed.keygen,seed.encrypt,raw))
    nativeSourceWindowLogStep K state (.prepare axes) (packet,tup [List.ofFn raw,second],v) =
      rspRecordAttempt K state (.prepare axes) (rspAttemptDecode decode (.prepare axes) seed (List.ofFn raw)) second := by
  intro packet v
  have hOld := rspAttemptDecode_eq_original decode (.prepare axes) seed raw
  change rspAttemptDecode decode (.prepare axes) seed (List.ofFn raw) =
    oldSourceLabel S κ L first axes decode (seed.keygen,seed.encrypt,raw) at hOld
  rw [hOld]
  unfold nativeSourceWindowLogStep rspRecordAttempt
  simp only [listOfRawBits_getD,v,preparationBits]

/-- A fixed reconstructed label for the corrected marked recorder feeds
the same preparation log as the original marked replay. -/
theorem nativeSourceWindowLogStep_markedPrepare {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (K : ℕ) (state : RSPAttemptLog) (reference : Question 9)
    (axes : SourceAxisRequest) (row : RSPMarkedAttemptRecord S κ L bits) (fresh : Fin 8 → Axis) :
    let old := rspMarkedFirstLabel decode (.prepare axes) reference row.policy row.coins row.raw.1
    let current := independentMarkedFirstLabel decode (.prepare axes) reference row.policy fresh row.coins row.raw.1
    let label := rspMarkedFinalLabelCode row.policy current row.reconstructed
    let packet := independentMarkedFirstPacket (.prepare axes) reference row.policy fresh row.coins
    nativeSourceWindowLogStep K state (.prepare axes) (packet,tup [row.raw.1,row.raw.2],preparationBits label) =
      rspRecordAttempt K state (.prepare axes) (rspMarkedFinalLabelCode row.policy old row.reconstructed) row.raw.2 := by
  intro old current label packet
  have hLabel : label = rspMarkedFinalLabelCode row.policy old row.reconstructed :=
    independentMarkedFinalLabel_eq decode (.prepare axes) reference row.policy fresh row.coins row.raw.1 row.reconstructed
  dsimp only [nativeSourceWindowLogStep,rspRecordAttempt]
  simp only [listOfRawBits_getD,preparationBits,hLabel]

/-- Read the exact source checks and retained labels directly from the
chronological public-packet and private-verdict records. -/
def nativeSourceWindowPrefixLog (K : ℕ) (req : ℕ → RSPAttemptRequest)
    (record : ℕ → NativeSourcePublicRecord) : ℕ → RSPAttemptLog
  | 0 => RSPAttemptLog.empty
  | i+1 => nativeSourceWindowLogStep K (nativeSourceWindowPrefixLog K req record i) (req i) (record i)

/-- The record of a literal source reply pair. The original ciphertext
packet and both raw replies are kept. The output bits retain the
private test verdict or the actual decoded label of a retained call. -/
def nativeSourceIndexedRecord {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) : NativeSourcePublicRecord :=
  let req := rspIndexedRequest C₀ d modes coins i
  let decoded := rspAttemptDecode decode req (coins i) (reply i).1
  let bits := match req with
    | .test trial => fun j : Fin 9 => decide (j.val = 0) && trial.acceptsReport decoded (reply i).2
    | .prepare _ =>
      if (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length < modes.length
      then preparationBits decoded else fun _ => false
  (rspAttemptFirstPacket req (coins i),tup [(reply i).1,(reply i).2],bits)

/-- The native recorded prefix decodes to exactly the original indexed
source verifier log. The first-response cryptographic seeds influence
that log only through the retained verdict and label bits. -/
theorem nativeSourceWindowPrefixLog_indexed {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) :
    nativeSourceWindowPrefixLog modes.length (rspIndexedRequest C₀ d modes coins)
      (nativeSourceIndexedRecord decode C₀ d modes coins reply) i =
      rspIndexedLog decode C₀ d modes coins reply i := by
  induction i with
  | zero => simp [nativeSourceWindowPrefixLog,rspIndexedLog,RSPAttemptLog.empty,rspKeptIndices]
  | succ i ih =>
    rw [nativeSourceWindowPrefixLog,ih,rspIndexedLog_succ]
    let log := rspIndexedLog decode C₀ d modes coins reply i
    let req := rspIndexedRequest C₀ d modes coins i
    let answer := rspAttemptDecode decode req (coins i) (reply i).1
    have hCount : log.retained.length = (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length := by
      simp only [log,rspIndexedLog,List.length_reverse,List.length_map]
    have hReq : rspAttemptRequest C₀ d modes log (coins i) = req := by
      unfold rspAttemptRequest req rspIndexedRequest
      rw [hCount]
    change nativeSourceWindowLogStep modes.length log req (nativeSourceIndexedRecord decode C₀ d modes coins reply i) =
      rspReplayAttempt decode C₀ d modes log (coins i) (reply i)
    unfold rspReplayAttempt
    rw [hReq]
    change _ = rspRecordAttempt modes.length log req answer (reply i).2
    cases h : req with
    | test trial =>
      simp [nativeSourceWindowLogStep,nativeSourceIndexedRecord,← show req = rspIndexedRequest C₀ d modes coins i from rfl,
        h,rspRecordAttempt,answer]
    | prepare axes =>
      by_cases hk : log.retained.length < modes.length
      · have hk' : (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length < modes.length := hCount ▸ hk
        simp only [nativeSourceWindowLogStep,nativeSourceIndexedRecord,
          ← show req = rspIndexedRequest C₀ d modes coins i from rfl,h,hk',if_true,rspRecordAttempt,hk]
        simp only [listOfRawBits_getD,preparationBits,answer,h]
      · exact nativeSourceWindowLogStep_surplus modes.length log axes _ answer _ (Nat.le_of_not_gt hk)

/-- This is the concrete state used to form the terminal tag challenge
and check its Bell replies in the actual source verifier. -/
theorem nativeSourceWindowPrefixLog_verifier (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) :
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    let reply := fun i => (rspCompletedReplies raw).getD i ([],[])
    nativeSourceWindowPrefixLog modes.length (rspIndexedRequest C₀ d modes coins)
        (nativeSourceIndexedRecord decode C₀ d modes coins reply) (raw.length/2) =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw := by
  intro coins reply
  rw [nativeSourceWindowPrefixLog_indexed,rspVerifierPrefixLog_eq_indexed]

/-- Once the literal attempts are complete, the outgoing tag request
is computed from the grouped records. -/
theorem rspVerifierNext_after_windowLog (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hLength : raw.length = 2*rspAttemptCount C₀ modes.length d) :
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    let reply := fun i => (rspCompletedReplies raw).getD i ([],[])
    let n := rspAttemptCount C₀ modes.length d
    let log := nativeSourceWindowPrefixLog modes.length (rspIndexedRequest C₀ d modes coins)
      (nativeSourceIndexedRecord decode C₀ d modes coins reply) n
    rspVerifierNext S κ L bits C₀ d r modes decode tape raw =
      if rspAttemptChecks C₀ d modes.length log then rspVerifierTagMessage r log else [] := by
  intro coins reply n log
  have hDiv : raw.length / 2 = n := by omega
  have hLog : log = rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw := by
    rw [← nativeSourceWindowPrefixLog_verifier]
    dsimp only [log]
    rw [hDiv]
  have hCount := rspVerifierPrefixLog_count S κ L bits C₀ d modes decode tape raw
  rw [hDiv] at hCount
  rw [hLog]
  simp only [rspVerifierNext, hCount, n, lt_self_iff_false, if_false, hLength, true_and]

/-- After the original tag reply, all source acceptance checks depend
on the grouped chronological records and that reply. -/
theorem rspVerifierAccepted_after_windowLog (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hLength : raw.length = 2*rspAttemptCount C₀ modes.length d) (tag : Str) :
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    let reply := fun i => (rspCompletedReplies raw).getD i ([],[])
    let n := rspAttemptCount C₀ modes.length d
    let log := nativeSourceWindowPrefixLog modes.length (rspIndexedRequest C₀ d modes coins)
      (nativeSourceIndexedRecord decode C₀ d modes coins reply) n
    rspVerifierAccepted S κ L bits C₀ d r modes decode tape (raw ++ [tag]) =
      (rspAttemptChecks C₀ d modes.length log && rspTagReplyAccepted r log tag) := by
  intro coins reply n log
  have hDiv : raw.length / 2 = n := by omega
  have hLog : log = rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw := by
    rw [← nativeSourceWindowPrefixLog_verifier]
    dsimp only [log]
    rw [hDiv]
  rw [hLog]
  simp only [rspVerifierAccepted, List.length_append,List.length_singleton,hLength,decide_true]
  rw [← hLength, List.take_left, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

end QSampVerif.HNTest.NativeLabel
