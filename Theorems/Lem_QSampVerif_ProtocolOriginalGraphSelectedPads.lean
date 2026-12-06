import Theorems.Lem_QSampVerif_ProtocolOriginalGraphRecordedRows
import Theorems.Lem_QSampVerif_ProtocolSelectedTerminalPadCoordinates

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open RSPMBQCSharedReplay MBQCPadWord

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

/-- The actual binary terminal pad of each physical graph row after its
published downgrade. This is the pad carried by the original verifier. -/
def originalGraphBinaryPads (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (front : ClassicalVerifier) (x : Str) (tail : Transcript) (row : Rows plans) : ZMod 2 × ZMod 2 :=
  let key := mbqcOriginalTerminalReplayKey plans keys mask front x tail row
  (key.1,downgradePhase key.1 key.2)

/-- Two realizations of the original graph may vary on all graph coins,
source attempts, and nonselected terminal pads. Their selected literal
records agree if their binary pad coordinates agree on selected rows. -/
theorem protocolOriginalGraph_selectedTerminalKeys_of_binaryPads (S : QFHEScheme) (front V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (leftTape rightTape : Str) (p : RSPPublicSetup)
    (beforeL beforeR tailL tailR : Transcript) (logL logR : RSPAttemptLog) (hCap : V.msgBound = front.msgBound) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary leftTape
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let keys (tape : Str) (log : RSPAttemptLog) := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let padsL := originalGraphBinaryPads plans (keys leftTape logL) (mbqcMaskTape leftTape bits m) front x tailL
    let padsR := originalGraphBinaryPads plans (keys rightTape logR) (mbqcMaskTape rightTape bits m) front x tailR
    let recordedL := protocolCCZRecordedKeys S V lam C boundary leftTape (beforeL++tailL) p
    let recordedR := protocolCCZRecordedKeys S V lam C boundary rightTape (beforeR++tailR) p
    leftTape.drop boundary = rightTape.drop boundary →
    beforeL.length = start → beforeR.length = start →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) leftTape (beforeL.map fun row => row.2.take (V.msgBound x)) = logL →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) rightTape (beforeR.map fun row => row.2.take (V.msgBound x)) = logR →
    (∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      ∀ (a : Fin plans.length) (r : Fin plans[a].shape.rows), a.val = preparationRevealCopyOffset reveals i.val+j →
        r.val < (jobs.getD i.val .zero).resourceRows v → padsL ⟨a,r⟩ = padsR ⟨a,r⟩) →
    PreparationSelectedTerminalKeysEq v jobs reveals (mbqcVerifierCopies 0 0 start plans) recordedL recordedR := by
  intro x plans v jobs reveals N start bits m keys padsL padsR recordedL recordedR hTape
    hStartL hStartR hLogL hLogR hPads
  have hPlanR : protocolRosterPlansFromTape lam C boundary rightTape = plans :=
    (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary leftTape rightTape le_rfl hTape).symm
  let copies := mbqcVerifierCopies 0 0 start plans
  have hL : recordedL.length = (copies.map MBQCVerifierCopy.terminalRounds).sum :=
    protocolCCZRecordedKeys_length S V lam C boundary leftTape (beforeL++tailL) p
  have hR := protocolCCZRecordedKeys_length S V lam C boundary rightTape (beforeR++tailR) p
  change recordedR.length = ((mbqcVerifierCopies 0 0 start
    (protocolRosterPlansFromTape lam C boundary rightTape)).map MBQCVerifierCopy.terminalRounds).sum at hR
  rw [hPlanR] at hR
  have hSerializeL (j : Fin plans.length) (r : Fin plans[j].shape.rows) (hCol : 0 < plans[j].shape.columns) :
      recordedL.getD (mbqcTerminalKeyIndex copies j.val r.val) [] =
        [decide ((padsL ⟨j,r⟩).1 = 1),decide ((padsL ⟨j,r⟩).2 = 1)] :=
    protocolCCZRecordedKeys_originalGraphRow S front V lam C boundary leftTape p beforeL tailL logL hCap hStartL hLogL j r hCol
  have hSerializeR :
      ∀ (j : Fin plans.length) (r : Fin plans[j].shape.rows), 0 < plans[j].shape.columns →
        recordedR.getD (mbqcTerminalKeyIndex copies j.val r.val) [] =
          [decide ((padsR ⟨j,r⟩).1 = 1),decide ((padsR ⟨j,r⟩).2 = 1)] := by
    let property (q : List MBQCCopyPlan) :=
      ∀ (j : Fin q.length) (r : Fin q[j].shape.rows), 0 < q[j].shape.columns →
        let m := mbqcPlanVertices q
        let pads := originalGraphBinaryPads q (rspMBQCKeyList logR m (mbqcKeyTape rightTape bits m))
          (mbqcMaskTape rightTape bits m) front x tailR
        recordedR.getD (mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 start q) j.val r.val) [] =
          [decide ((pads ⟨j,r⟩).1 = 1),decide ((pads ⟨j,r⟩).2 = 1)]
    have hOriginal : property (protocolRosterPlansFromTape lam C boundary rightTape) :=
      protocolCCZRecordedKeys_originalGraphRow S front V lam C boundary rightTape p beforeR tailR logR hCap hStartR hLogR
    exact Eq.mp (congrArg property hPlanR) hOriginal
  exact PreparationSelectedTerminalKeysEq.of_pad_coordinates (start := start) jobs reveals plans recordedL recordedR padsL padsR
    hL hR (protocolSelectedTerminalPadCoordinates_fit lam C boundary start leftTape recordedL hL.ge)
    (fun j r h => ⟨hSerializeL j r h,hSerializeR j r h⟩) hPads

end

end QSampVerif.HNTest.NativeMeasurement
