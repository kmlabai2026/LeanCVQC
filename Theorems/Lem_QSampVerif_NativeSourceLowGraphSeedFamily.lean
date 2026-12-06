import Theorems.Lem_QSampVerif_NativeSourceLowFixedPath
import Theorems.Lem_QSampVerif_NativeSourceRawLogRealized
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedWitnessFamily

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement MarkedSourcePrepass MBQCPadWord NativeFixedTranscript
open scoped Classical

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- Each complete low-order original source path supplies the verifier
data for all full graph seed replays. Each replay retains the original
source score and Bell guard and uses the given authenticated later tape. -/
theorem NativeSourceLowFixedPath.originalGraphSeedFamily {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side]
    (P : Prover) (cap : ℕ) (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap) (plans : List MBQCCopyPlan) (after : Str)
    (marks : Finset (RSPTagVertex p.side))
    (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel) :
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    let pick := rspIndexedChoice p.calibration K p.defect coins
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S p.security p.depth windows family),
    let prior := (path.log K).withCheckedTags p.side marks tags
    path.request = request → path.decode = sourceFirstDecoder p.evalCode →
    mbqcPlanVertices plans ≤ windows.before.length → p.side*p.side ≤ windows.before.length →
    rspAttemptChecks p.calibration p.defect K (path.log K) = true →
    ∃ (log : Seed plans → RSPAttemptLog) (w : Seed plans → Str × Transcript),
      ∀ seed, ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) ∧
        (w seed).1.drop (bits+(4*mbqcPlanVertices plans+mbqcPlanVertices plans)) = after ∧
        originalRSPGraphSeed plans (log seed) (w seed).1 bits = seed ∧
        K ≤ (log seed).retained.length ∧
        rspAttemptChecks p.calibration p.defect K (log seed) = true ∧
        rspVerifierTagMessage p.side (log seed) = rspVerifierTagMessage p.side prior ∧
        ∀ reply, rspTagReplyAccepted p.side (log seed) reply = rspTagReplyAccepted p.side prior reply := by
  intro K N bits setup cipher coins pick request windows family path prior hRequest hDecode hSlots hTags hScore
  have hWindow := rspSourceKeepWindows_spec pick K N
  have hPrep : ∀ i : Fin windows.before.length, sourceRequestPrepares path.request (windows.before.get i).2 = true := by
    intro i
    have hMem : (windows.before.get i).2 ∈ rspKeptIndices pick K N := by
      rw [← hWindow.1]
      exact List.mem_map_of_mem (f := Prod.snd) (List.get_mem windows.before i)
    have hChoose := (List.mem_filter.mp (List.mem_of_mem_take hMem)).2
    rw [hRequest,nativeSourceIndexedRequest_prepares]
    exact hChoose
  obtain ⟨rows,hClock,hRows,hValid,_⟩ := path.openedRows hPrep
  have hValid' : ∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request := by
    rw [← hDecode,← hRequest]
    exact hValid
  obtain ⟨secrets,raw,label,hActual,hLog,hWin⟩ :=
    nativeSourceRawLog_protectedData p cap hCode hPackets hCap hNine path.trailing.1 rows setup cipher
      (hClock.trans hWindow.2) hRows hValid'
  let actualCoins := rspSourceSectionCoins setup secrets
  let actual := rspIndexedRequest p.calibration p.defect p.modes actualCoins
  have hKeep : rspIndexedChoice p.calibration K p.defect actualCoins = pick :=
    (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes actualCoins).symm.trans
      ((congrArg sourceRequestPrepares hActual).trans (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes coins))
  have hLog' : path.log K = nativeSourceProtectedLog K N actual label := by
    unfold NativeSourceLowFixedPath.log
    rw [hRequest]
    exact hLog
  have hPrior : prior = (nativeSourceProtectedLog K N actual label).withCheckedTags p.side marks tags :=
    congrArg (fun log => log.withCheckedTags p.side marks tags) hLog'
  have hPassed : rspAttemptChecks p.calibration p.defect K
      ((nativeSourceProtectedLog K N actual label).withCheckedTags p.side marks tags) = true := by
    rw [← hPrior,RSPAttemptLog.withCheckedTags_score]
    exact hScore
  have hLength : (rspKeptIndices (rspIndexedChoice p.calibration K p.defect actualCoins) K N).length =
      windows.before.length := by rw [hKeep,← hWindow.1,List.length_map]
  rw [hPrior]
  exact originalRSPGraphSeedFamily_realized p cap A hCode actualCoins raw label marks tags plans after
    (hLength.symm ▸ hSlots) (hLength.symm ▸ hTags) hWin hPassed

end QSampVerif.HNTest.NativeLabel
