import Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript

/-- Replacing the original post-source tape leaves all completed
source attempts and their original clipped replies intact. -/
theorem protocolSourceLogOf_append_tail (S : QFHEScheme) (p : RSPPublicSetup) (cap : ℕ)
    (source left right : Str) (history : Transcript) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    history.length = 2*N → source.length = N*rspAttemptCoinWidth S p.security p.depth p.bits →
    protocolSourceLogOf S p cap (source++left) history = protocolSourceLogOf S p cap (source++right) history := by
  intro N hLength hSource
  let raw := history.map fun row => row.2.take cap
  have hCount : (rspCompletedReplies raw).length = N := by
    rw [rspCompletedReplies_length,show raw.length = history.length from List.length_map ..,hLength]
    omega
  unfold protocolSourceLogOf rspVerifierPrefixLog rspPrefixRows
  apply congrArg (rspReplayAttempts (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes RSPAttemptLog.empty)
  apply List.map_congr_left
  intro row hRow
  have hi := List.snd_lt_of_mem_zipIdx hRow
  change row.2 < (rspCompletedReplies raw).length at hi
  rw [hCount] at hi
  exact congrArg (fun coins => (coins,row.1))
    ((rspAttemptCoinsAt_append S p.security p.depth p.bits N row.2 source left hSource hi).trans
      (rspAttemptCoinsAt_append S p.security p.depth p.bits N row.2 source right hSource hi).symm)

/-- A realizing original source history can be reused verbatim across
all graph pad and sweep-mask tapes. -/
theorem ProtocolSourceLogRealized.rebase {S : QFHEScheme} {p : RSPPublicSetup} {cap : ℕ}
    {left right : Str} {log : RSPAttemptLog} {tape : Str} {history : Transcript}
    (h : ProtocolSourceLogRealized S p cap left log (tape,history)) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let width := N*rspAttemptCoinWidth S p.security p.depth p.bits
    width ≤ tape.length →
    ProtocolSourceLogRealized S p cap right log (tape.take width++right,history) := by
  intro N width hWidth
  let source := tape.take width
  have hSource : source.length = width := by simp only [source,List.length_take,Nat.min_eq_left hWidth]
  have hJoin : source++left = tape := by
    have hDrop : tape.drop width = left := h.2.1
    change tape.take width++left = tape
    rw [← hDrop,List.take_append_drop]
  have hLog : protocolSourceLogOf S p cap (source++right) history = protocolSourceLogOf S p cap tape history := by
    exact (protocolSourceLogOf_append_tail S p cap source right left history h.1 hSource).trans
      (congrArg (fun coins => protocolSourceLogOf S p cap coins history) hJoin)
  refine ⟨h.1,?_,hLog.trans h.2.2⟩
  change (source++right).drop width = right
  rw [← hSource,List.drop_append_length]

end QSampVerif.HNTest.NativeMeasurement
