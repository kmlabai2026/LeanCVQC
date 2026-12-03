import Theorems.Lem_QSampVerif_RSPLoggedTagChecks
import Theorems.Lem_QSampVerif_RSPLoggedMBQCReplay
import Theorems.Lem_QSampVerif_RSPNativeWindowFrontReplay
import Theorems.Lem_QSampVerif_RSPMBQCFrontAccept

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript MBQCPadWord

/-- The source and trap verdicts can be evaluated on an opaque challenge
history. Only private retained labels and the actual Bell and edge
reports enter the two verifier callbacks. -/
theorem rspLoggedPreparationVerdict_exact {S : QFHEScheme} :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape privateTape keyTape maskTape : Str) (tr reportOnly : Transcript)
        (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan),
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let start := 2*N+1
        let first := start+mbqcPlanEdgeRounds plans
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 start plans
        let raw := (tr.take start).map fun row => row.2.take (V.msgBound x)
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let tag := raw.getD (2*N) []
        let source := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let keys := rspMBQCKeyList log m keyTape
        let checks := copies.map fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns
        m ≤ p.modes.length → (∀ q ∈ plans, q.Valid) → first ≤ tr.length →
        reportOnly.length = tr.length →
        (∀ j ≥ start, ((reportOnly.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
          ((tr.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
        f (tup [rspLoggedTagInput p.calibration p.defect p.modes.length p.side log tag,
          rspLoggedPreparedMBQCInput start first m keyTape maskTape (V.view x privateTape reportOnly) plans log]) =
          [source && checks.all id] := by
  obtain ⟨tagCheck,hTagCheck,hTag⟩ := rspLoggedTagChecks_polytime
  obtain ⟨trapCheck,hTrapCheck,hTrap⟩ := rspLoggedTrapFlags_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w : Str => [w.getD 0 false])
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let f (w : Str) := [(bit (tagCheck (field 0 w)) ++ trapCheck (field 1 w)).all id]
  have hf : PolyTimeComputable f :=
    conjunctionWord_polytime.comp ((hBit.comp (hTagCheck.comp (hField 0))).append (hTrapCheck.comp (hField 1)))
  refine ⟨f,hf,?_⟩
  intro V x tape privateTape keyTape maskTape tr reportOnly p hSide plans N start first m copies raw log tag source keys checks
    hSize hPlan hFirst hLength hRaw
  let tagArg := rspLoggedTagInput p.calibration p.defect p.modes.length p.side log tag
  let trapArg := rspLoggedPreparedMBQCInput start first m keyTape maskTape (V.view x privateTape reportOnly) plans log
  let w := tup [tagArg,trapArg]
  have hTagWord : field 0 w = tagArg := hF 0 ![tagArg,trapArg]
  have hTrapWord : field 1 w = trapArg := hF 1 ![tagArg,trapArg]
  have hRawLen : raw.length = start := by
    change ((tr.take start).map _).length = start
    rw [List.length_map,List.length_take,Nat.min_eq_left (by dsimp only [first] at hFirst; omega)]
  have hLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw.take (2*N)) = log :=
    rspVerifierPrefixLog_takeBeforeTag S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape raw N hRawLen.le
  have hSource : source = (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log tag) := by
    change (decide (raw.length = 2*N+1) && _ && _) = _
    rw [hRawLen,hLog]
    simp only [start,decide_true,Bool.true_and]
    rfl
  have hBitEq : bit (tagCheck tagArg) = [source] := by
    rw [hTag p.calibration p.defect p.modes.length p.side log tag,← hSource,hb _ (by cases source <;> decide)]
    cases source <;> rfl
  change f w = _
  unfold f
  rw [hTagWord,hTrapWord,hBitEq]
  cases hAccept : source
  · rfl
  · have hKeeps : p.modes.length ≤ log.retained.length :=
      (rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape raw hAccept).ge
    have hFlags := hTrap V x privateTape keyTape maskTape reportOnly start plans log
      (hSize.trans hKeeps) hPlan (hLength.symm ▸ hFirst)
    have hEq := mbqcPreparationChecks_eq_of_sourceLog start plans keys maskTape V x reportOnly tr hRaw
    rw [hFlags]
    exact congrArg (fun test : Bool => [test]) hEq

end QSampVerif.HNTest
