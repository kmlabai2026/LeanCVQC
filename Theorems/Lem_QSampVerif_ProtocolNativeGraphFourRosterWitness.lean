import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadProjection
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphSelectedPads
import Theorems.Lem_QSampVerif_ProtocolOriginalFourSharedSuffix

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys
attribute [local irreducible] protocolPreparationJobs protocolPreparationRunTapes protocolPrivatePermutation

/-- The physical leaf-to-row chart is fixed by the original roster
tapes. The actual terminal records change the keys stored on those
rows. -/
theorem FourRosterReplay.originalRosterTerminalByLeaf_eq_of_recordedKeys
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes left right : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes left)
    (Q : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes right) :
    R.originalRosterTerminalByLeaf = Q.originalRosterTerminalByLeaf := by
  apply Function.Embedding.ext
  intro a
  rfl

/-- The original roster recovered from the accepted front has exactly
the selected graph pad table on its own authenticated leaf addresses.
The private post-source tape and the full original front records are
the ones used by the subsequent Four and CCZ controllers. -/
theorem protocolNativeOriginalGraph_recordedRoster
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (lam : ℕ) (C : TargetCircuit) (tape reference : Str) (before tail : Transcript) (log : RSPAttemptLog)
    {referenceKeys : List Str} :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π := protocolPrivatePermutation lam C boundary reference
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let plans := preparationRosterPlans v d bits π jobs tapes
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let coin := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let history := before++tail
    let recorded := protocolCCZRecordedKeys S V lam C boundary tape history p
    let pads := originalGraphBinaryPads plans
      (rspMBQCKeyList log (mbqcPlanVertices plans) (mbqcKeyTape tape coin (mbqcPlanVertices plans)))
      (mbqcMaskTape tape coin (mbqcPlanVertices plans)) front x tail
    let Roster (keys : List Str) :=
      FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n start
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys
    ∀ (R₀ : Roster referenceKeys),
      tape.drop boundary = reference.drop boundary →
      history.length = front.rounds x →
      (front.output (front.view x tape history)).isSome = true →
      before.length = start →
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape (before.map fun row => row.2.take (V.msgBound x)) = log →
      (∀ j : Fin plans.length, 0 < plans[j].shape.columns) →
      ∃ R : Roster recorded, R.originalRosterSelectedGraphPadTable = pads ∘ R₀.originalRosterTerminalByLeaf := by
  intro x μ v d bits boundary π jobs tapes plans p N start coin history recorded pads Roster
    R₀ hSuffix hLength hAccept hStart hLog hColumns
  have hRoster : Nonempty (Roster recorded) := (FourRosterReplay.of_accepted_front_at_sharedSuffix hFront hAuth hLayout
    hCap hFrontCap hContext lam C tape reference history hSuffix hLength hAccept).1
  let R := Classical.choice hRoster
  refine ⟨R,?_⟩
  have hPlanReference : protocolRosterPlansFromTape lam C boundary reference = plans := by
    unfold plans π tapes protocolRosterPlansFromTape protocolPrivatePermutation
    rfl
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).trans hPlanReference
  let serialize (list : List MBQCCopyPlan) : Prop :=
    let m := mbqcPlanVertices list
    let pad := originalGraphBinaryPads list (rspMBQCKeyList log m (mbqcKeyTape tape coin m))
      (mbqcMaskTape tape coin m) front x tail
    ∀ (j : Fin list.length) (r : Fin list[j].shape.rows), 0 < list[j].shape.columns →
      recorded.getD (mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 start list) j.val r.val) [] =
        [decide ((pad ⟨j,r⟩).1 = 1),decide ((pad ⟨j,r⟩).2 = 1)]
  have hActual : serialize (protocolRosterPlansFromTape lam C boundary tape) :=
    protocolCCZRecordedKeys_originalGraphRow S front V lam C boundary tape p before tail log
      (hCap.trans hFrontCap) hStart hLog
  have hAll : serialize plans := hPlans ▸ hActual
  have hEmbedding := R.originalRosterTerminalByLeaf_eq_of_recordedKeys R₀
  rw [← hEmbedding]
  exact R.originalRosterSelectedGraphPadTable_recorded pads (fun j r => hAll j r (hColumns j))

end

end QSampVerif.HNTest.NativeMeasurement
