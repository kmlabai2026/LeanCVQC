import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserverReindex
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ MBQCPadWord
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- The exact original long-key list and sweep mask depend only on the
realized graph seed, even when the source log and four spare pad bits
used to realize that seed differ. -/
theorem originalRSPGraphSeed_words_of_realized (plans : List MBQCCopyPlan) (log : RSPAttemptLog)
    (tape : Str) (bits : ℕ) (seed : Seed plans) (hSeed : originalRSPGraphSeed plans log tape bits = seed) :
    let m := mbqcPlanVertices plans
    rspMBQCKeyList log m (mbqcKeyTape tape bits m) = List.ofFn seed.1 ∧ mbqcMaskTape tape bits m = List.ofFn seed.2 := by
  subst seed
  exact ⟨(originalRSPGraphSeed_keyList plans log tape bits).symm,rfl⟩

/-- The complete original terminal key log is the same for two exact
witnesses of one graph seed on the same graph and terminal replies.
Unused source labels and the earlier private source tape are arbitrary. -/
theorem protocolCCZRecordedKeys_eq_of_realizedGraphSeed
    (S : QFHEScheme) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (p : RSPPublicSetup) (leftTape rightTape : Str) (beforeL beforeR tail : Transcript)
    (logL logR : RSPAttemptLog) (plans : List MBQCCopyPlan)
    (hPlansL : plans = protocolRosterPlansFromTape lam C boundary leftTape)
    (hPlansR : plans = protocolRosterPlansFromTape lam C boundary rightTape)
    (seed : Seed plans) :
    let x := commonInput lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    beforeL.length = start → beforeR.length = start →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) leftTape (beforeL.map fun row => row.2.take (V.msgBound x)) = logL →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) rightTape (beforeR.map fun row => row.2.take (V.msgBound x)) = logR →
    originalRSPGraphSeed plans logL leftTape bits = seed →
    originalRSPGraphSeed plans logR rightTape bits = seed →
    protocolCCZRecordedKeys S V lam C boundary leftTape (beforeL++tail) p =
      protocolCCZRecordedKeys S V lam C boundary rightTape (beforeR++tail) p := by
  intro x N start bits hLenL hLenR hLogL hLogR hSeedL hSeedR
  obtain ⟨hKeysL,hMaskL⟩ := originalRSPGraphSeed_words_of_realized plans logL leftTape bits seed hSeedL
  obtain ⟨hKeysR,hMaskR⟩ := originalRSPGraphSeed_words_of_realized plans logR rightTape bits seed hSeedR
  have hRaw (j : ℕ) (hj : start ≤ j) :
      (((beforeL++tail).getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
        (((beforeR++tail).getD j ([],[])).2.take (V.msgBound x)).getD 0 false := by
    rw [List.getD_append_right _ _ _ _ (hLenL.trans_le hj),List.getD_append_right _ _ _ _ (hLenR.trans_le hj),
      hLenL,hLenR]
  have hTakeL : (beforeL++tail).take start = beforeL := by rw [← hLenL,List.take_append_length]
  have hTakeR : (beforeR++tail).take start = beforeR := by rw [← hLenR,List.take_append_length]
  unfold protocolCCZRecordedKeys
  dsimp only
  change (List.range _).map (mbqcTerminalKeyAt _ _ _ _ V x (beforeL++tail)) =
    (List.range _).map (mbqcTerminalKeyAt _ _ _ _ V x (beforeR++tail))
  rw [← hPlansL,← hPlansR,hTakeL,hTakeR,hLogL,hLogR,hKeysL,hKeysR,hMaskL,hMaskR]
  exact mbqcTerminalKeyLog_eq_of_sourceLog start plans (List.ofFn seed.1) (List.ofFn seed.2) V x
    (beforeL++tail) (beforeR++tail) hRaw

end

end QSampVerif.HNTest.NativeMeasurement
