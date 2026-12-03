import Theorems.Lem_QSampVerif_RSPMBQCSharedReplay

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCSharedRecords HonestSourceEval

noncomputable section

/-- The compact honest prover uses the native MBQC schedule covered by
the chronological shared replay. -/
theorem compactRecords_eq (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (sourceTrace : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape sourceTrace) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ tr, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceTrace.length p plans (next tr))
    (hKept : p.modes.length ≤ (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x))).retained.length)
    (a : Path (NativeMeasurement.compactMBQCProver (dimensions plans)) 0
      (mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum)) :
    let copies := dimensions plans
    let P := NativeMeasurement.compactMBQCProver copies
    let m := mbqcPlanVertices plans
    let records := adaptiveRecords P next 0 _ a sourceTrace
    let full := sourceTrace ++ records.map Prod.snd
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x))
    let keys := rspMBQCKeyList log m keyTape
    records = placedRecords (MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl)
      (jobs copies (replay plans sourceTrace.length keys maskTape V x full)) := by
  intro copies P m records full log keys
  have hData : 0 + mbqcVertexCount copies ≤ m := Nat.zero_add _ ▸ le_rfl
  have hWork : m+mbqcVertexCount copies*7 ≤ P.n := le_rfl
  refine adaptiveRecords_eq S setup V x tape keyTape maskTape p plans P next 0 sourceTrace 0 m hData hWork
    hCols hSetup hValid hPlans hModes hCap hNext hKept a ?_
  intro placed j hj
  let B := replay plans sourceTrace.length keys maskTape V x full
  let bank := MBQCCopyBanks.bank 0 m copies hData hWork
  have hLen := congrArg List.length (steps_match 0 m copies hData hWork B)
  change ((placedRecords bank (jobs copies B)).map Prod.fst).length = ((placed.1 ++ placed.2).map some).length at hLen
  simp only [List.length_map,placedRecords_length copies bank B hCols] at hLen
  have hj' : j < (placed.1 ++ placed.2).length := hLen ▸ hj
  let steps := placed.1 ++ placed.2
  have hAt : P.steps[0+j]? = steps[j]? := congrArg (fun i : ℕ => steps[i]?) (Nat.zero_add j)
  change (steps.map some)[j]? = some P.steps[0+j]?
  rw [hAt,List.getElem?_map,List.getElem?_eq_getElem hj']
  rfl

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
