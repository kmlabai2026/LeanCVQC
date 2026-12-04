import Theorems.Lem_QSampVerif_NativeSourcePostBellHistory
import Theorems.Lem_QSampVerif_NativeSourcePostBellCallbacks
import Theorems.Lem_QSampVerif_RSPRealizedReplacementLabels

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeMeasurement TriorthogonalCCZ
attribute [local irreducible] protocolScale protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The protected log of a phase context is realized in the original
verifier's transcript format, with the same actual verdicts and
chronological keep positions even after reconstructing labels. -/
theorem protocolNativeProtectedSourceLog_realized {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str)
    (label : ℕ → Qubits 9) (later : Str) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let clipped (i : ℕ) := ((raw i).1.take cap,(raw i).2.take cap)
    let log := nativeSourceProtectedLog p.modes.length N request label
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins clipped i) →
    ∃ w, ProtocolSourceLogRealized S p cap later log w := by
  intro N request clipped log hTests
  have hLog : log = rspRestoredLabels
      (rspIndexedLog (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins clipped N) label :=
    nativeSourceProtectedLog_eq_indexed_replace p.calibration p.defect N p.modes (sourceFirstDecoder p.evalCode)
      coins clipped label hTests
  rw [hLog]
  exact protocolReconstructedSourceLog_realized p cap A hCode coins clipped label later
    (fun i _ => ⟨List.length_take_le _ _,List.length_take_le _ _⟩)

/-- After the actual source score and Bell predicates pass, the
protected retained history determines the original continuation.
The same synthetic replay works for all reconstructed source labels
with the fixed original setup and later coins. -/
theorem protocolNativeProtectedPostBell_view_eq {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true)
    (lam : ℕ) (C : TargetCircuit) (base : Str) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let cap := V.msgBound x
    let later := base.drop sourceBits
    let after := V.rounds x-(2*N+1)
    ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
      (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (label : ℕ → Qubits 9)
      (bell actualTape : Str) (actual : Transcript),
      let log := nativeSourceProtectedLog p.modes.length N (rspIndexedRequest p.calibration p.defect p.modes coins) label
      let decode := sourceFirstDecoder p.evalCode
      let actualRaw := actual.map (fun row => row.2.take cap)
      let actualLog := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode actualTape actualRaw
      rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
      rspAttemptChecks p.calibration p.defect p.modes.length log = true →
      bell.length ≤ cap →
      (∀ _ : NeZero p.side, rspTagReplyAccepted p.side log bell = true) →
      actual.length = 2*N+1 → actualTape.drop sourceBits = later → actualLog.retainedLabels = log.retainedLabels →
      (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        decode actualTape actualRaw = true) →
      let rows := (log.retained.reverse.map fun row => A.attemptRow seed row.axes row.label)++A.attemptPadding seed (N-p.modes.length)
      let view (tail : Transcript) := rspSyntheticView x later rows bell
        (tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap])))
      (∀ tail : Transcript, tail.length = after → V.output (V.view x actualTape (actual++tail)) = V.output (view tail)) ∧
      (∀ tail : Transcript, tail.length < after →
        (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x actualTape (actual++tail++extra))).isSome = true) →
        V.next (V.view x actualTape (actual++tail)) = V.next (view tail)) := by
  intro x plans p N sourceBits cap later after A seed coins label bell actualTape actual log decode actualRaw actualLog
    hSeed hChecks hLength hBell hActual hLater hActualLog hAccept rows view
  let tape := rows.flatMap Prod.fst++later
  let history := rspSyntheticPrefix rows bell
  let raw := history.map (fun row => row.2.take cap)
  let side : NeZero p.side := ⟨(hFront lam C base).2.2.2.1.2.2.2.1.ne'⟩
  let _ := side
  have hCode : p.evalCode = sourceCircuit.code := by
    unfold p protocolPreparationFrontSetup
    exact congrArg COCircuit.code (hFront lam C base).1
  have hBoundary : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  have hPlans : protocolRosterPlansFromTape lam C (offset x).length actualTape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C sourceBits (offset x).length actualTape base hBoundary hLater
  obtain ⟨hHistory,hTape,hRows,hLog,hBellRealized⟩ :=
    nativeSourceProtectedSyntheticPrefix p.calibration p.defect p.side p.modes coins label A seed later bell hSeed hLength hChecks
  have hLog' : (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw).retainedLabels =
      log.retainedLabels := by
    unfold decode
    rw [hCode]
    exact hLog
  have hAccept' (_ : NeZero p.side) : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      decode tape raw = true := by
    unfold decode
    rw [hCode]
    exact hBellRealized.trans (hBell side)
  have h := hSuffix lam C actualTape tape actual history
  dsimp only at h
  rw [show protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length actualTape = plans from hPlans] at h
  have hRun := h hActual hHistory (hLater.trans hTape.symm) (hActualLog.trans hLog'.symm)
    (fun side => ⟨hAccept side,hAccept' side⟩)
  have hView (tail : Transcript) : view tail = V.view x tape (history++replayTail true tail) :=
    rspSyntheticView_eq_view V x later rows bell (replayTail true tail) hRows hLength
  exact ⟨fun tail hLen => (hRun.1 tail hLen).trans (congrArg V.output (hView tail)).symm,
    fun tail hLen hLive => (hRun.2 tail hLen hLive).trans (congrArg V.next (hView tail)).symm⟩

end QSampVerif.HNTest.NativeLabel
