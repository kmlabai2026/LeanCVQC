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

end QSampVerif.HNTest.NativeLabel
