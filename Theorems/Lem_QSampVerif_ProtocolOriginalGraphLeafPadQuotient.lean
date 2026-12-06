import Theorems.Lem_QSampVerif_ProtocolGraphSelectedRowCoverage
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphSelectedPads

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open TriorthogonalCCZ
open scoped Classical Matrix

attribute [local irreducible] protocolScale

attribute [local irreducible] protocolCCZRecordedKeys originalGraphBinaryPads

/-- On the exact original roster, equality of the selected leaf product
pad coordinates is equality of the literal selected terminal wire log.
The other original graph coins and retained ciphertext can vary. -/
theorem protocolOriginalGraph_selectedTerminalKeys_of_leafPads (S : QFHEScheme) (front V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (referenceTape leftTape rightTape : Str) (p : RSPPublicSetup)
    (beforeL beforeR tailL tailR : Transcript) (logL logR : RSPAttemptLog) (hCap : V.msgBound = front.msgBound)
    {base ambient gates reports : ℕ} {recorded : List Str} :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let coinBits := protocolCoinPrecision μ
    let π := protocolPrivatePermutation lam C boundary referenceTape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary referenceTape
    let reveals := protocolPreparationRevealRows lam C boundary referenceTape
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let keys (tape : Str) (log : RSPAttemptLog) := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let padsL := originalGraphBinaryPads plans (keys leftTape logL) (mbqcMaskTape leftTape bits m) front x tailL
    let padsR := originalGraphBinaryPads plans (keys rightTape logR) (mbqcMaskTape rightTape bits m) front x tailR
    let recordedL := protocolCCZRecordedKeys S V lam C boundary leftTape (beforeL++tailL) p
    let recordedR := protocolCCZRecordedKeys S V lam C boundary rightTape (beforeR++tailR) p
    ∀ (R : FourRosterReplay v depth coinBits base ambient start gates reports π jobs tapes recorded),
    leftTape.drop boundary = referenceTape.drop boundary → rightTape.drop boundary = referenceTape.drop boundary →
    beforeL.length = start → beforeR.length = start →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) leftTape (beforeL.map fun row => row.2.take (V.msgBound x)) = logL →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) rightTape (beforeR.map fun row => row.2.take (V.msgBound x)) = logR →
    padsL ∘ R.originalRosterTerminalByLeaf = padsR ∘ R.originalRosterTerminalByLeaf →
    PreparationSelectedTerminalKeysEq v jobs reveals (mbqcVerifierCopies 0 0 start plans) recordedL recordedR := by
  intro x plans μ v depth coinBits π jobs tapes reveals N start bits m keys padsL padsR recordedL recordedR R
    hSameL hSameR hLengthL hLengthR hLogL hLogR hPad
  have hPlans : protocolRosterPlansFromTape lam C boundary leftTape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary leftTape referenceTape le_rfl hSameL
  obtain ⟨_,hReveals,_,_⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary
    leftTape referenceTape le_rfl hSameL
  let property (q : List MBQCCopyPlan) (rows : List PreparationRevealRow) :=
    let m := mbqcPlanVertices q
    let keys (tape : Str) (log : RSPAttemptLog) := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let l := originalGraphBinaryPads q (keys leftTape logL) (mbqcMaskTape leftTape bits m) front x tailL
    let r := originalGraphBinaryPads q (keys rightTape logR) (mbqcMaskTape rightTape bits m) front x tailR
    (∀ (i : Fin jobs.length) j, j ∈ (rows.getD i.val ([],[])).2 →
      ∀ (a : Fin q.length) (u : Fin q[a].shape.rows), a.val = preparationRevealCopyOffset rows i.val+j →
        u.val < (jobs.getD i.val .zero).resourceRows v → l ⟨a,u⟩ = r ⟨a,u⟩) →
    PreparationSelectedTerminalKeysEq v jobs rows (mbqcVerifierCopies 0 0 start q) recordedL recordedR
  have hOriginal : property (protocolRosterPlansFromTape lam C boundary leftTape)
      (protocolPreparationRevealRows lam C boundary leftTape) :=
    protocolOriginalGraph_selectedTerminalKeys_of_binaryPads S front V lam C boundary leftTape rightTape p
      beforeL beforeR tailL tailR logL logR hCap (hSameL.trans hSameR.symm) hLengthL hLengthR hLogL hLogR
  have hCommon : property plans reveals := Eq.mp (congrArg₂ property hPlans hReveals) hOriginal
  refine hCommon (fun i j hSelect a r hCopy hRow => ?_)
  have hr : r.val < jobs[i].resourceRows v := by
    rwa [List.getD_eq_getElem _ _ i.isLt] at hRow
  obtain ⟨q,hq⟩ := R.originalRosterTerminalByLeaf_covers i j hSelect r hCopy hr
  have h := congrFun hPad q
  change padsL (R.originalRosterTerminalByLeaf q) = padsR (R.originalRosterTerminalByLeaf q) at h
  rw [hq] at h
  exact h

end QSampVerif.HNTest.NativeMeasurement
