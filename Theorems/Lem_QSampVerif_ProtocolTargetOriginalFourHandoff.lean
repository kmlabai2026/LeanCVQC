import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourColumns
import Theorems.Lem_QSampVerif_ProtocolTargetInitializedBank

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ NativeEvalProgram HNTest HNTest.NativeMeasurement NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

/-- The original Four replay already determines the concrete accepted
target chart from its public placement and terminal key bytes. -/
def HNTest.NativeMeasurement.FourRosterReplay.targetAcceptedLayout
    {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys) :
    TargetAcceptedLayout v depth ambient lam C :=
  ⟨bits,base,sourceRounds,π,tapes,keys,F.rows,F.fits,F.keyCount,F.keyWidth⟩

theorem TargetAcceptedLayout.eq_of_matchesFourData
    {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys)
    (h : B.MatchesFourData bits base sourceRounds π tapes keys) :
    B = F.targetAcceptedLayout := by
  cases B
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

/-- A later accepted target history reads the same original terminal
key words as the disclosure boundary of that history. -/
theorem TargetAcceptedLayout.matchesFourData_prefix
    {v depth ambient lam bits base sourceRounds : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes : List Str}
    (B : TargetAcceptedLayout v depth ambient lam C) (S : QFHEScheme) (V : ClassicalVerifier)
    (boundary : ℕ) (tape : Str) (preparation full : Transcript) (p : RSPPublicSetup)
    (hPrefix : preparation <+: full)
    (h : B.MatchesFourData bits base sourceRounds π tapes (protocolCCZRecordedKeys S V lam C boundary tape full p)) :
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let first := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let copies := mbqcVerifierCopies 0 0 first plans
    first+mbqcPlanEdgeRounds plans+(copies.map MBQCVerifierCopy.terminalRounds).sum ≤ preparation.length →
    B.MatchesFourData bits base sourceRounds π tapes (protocolCCZRecordedKeys S V lam C boundary tape preparation p) := by
  intro plans first copies hFit
  have hKeys := protocolCCZRecordedKeys_take S V lam C boundary tape full p preparation.length hFit
  rw [← List.prefix_iff_eq_take.mp hPrefix] at hKeys
  exact hKeys.symm ▸ h

/-- Reopen the accepted target layout on the concrete preparation
prefix and its unchanged later private tape. This identifies the exact
serialized key bank consumed by the original Four replay. -/
theorem TargetAcceptedLayout.matchesFourData_disclosure
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit)
    (tape referenceTape : Str) (preparation full : Transcript) {ambient : ℕ} :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let referencePlans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let ref := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length referencePlans
    ∀ B : TargetAcceptedLayout v depth ambient lam C,
      preparation <+: full → front.rounds x ≤ preparation.length → plans = referencePlans →
      B.MatchesFourData (protocolCoinPrecision μ) (physicalBase x).length
        (2*rspAttemptCount p.calibration p.modes.length p.defect+1)
        (protocolPrivatePermutation lam C boundary tape) (protocolPreparationRunTapes lam C boundary tape)
        (protocolCCZRecordedKeys S V lam C boundary tape full p) →
      B.MatchesFourData (protocolCoinPrecision μ) (physicalBase x).length
        (2*rspAttemptCount ref.calibration ref.modes.length ref.defect+1)
        (protocolPrivatePermutation lam C boundary tape) (protocolPreparationRunTapes lam C boundary tape)
        (protocolCCZRecordedKeys S V lam C boundary tape preparation ref) := by
  intro x μ v depth boundary plans referencePlans p ref B hPrefix hLen hPlans hFull
  obtain ⟨_,_,_,_,_,_,hClock,_,_,_⟩ := hFront lam C tape
  let first := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
  have hFit : first+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 first plans).map MBQCVerifierCopy.terminalRounds).sum ≤ preparation.length := by
    rw [mbqcVerifierCopies_terminalRounds,protocolRosterPlansFromTape_geometry lam C boundary tape]
    exact hClock ▸ hLen
  have hPrefixData := B.matchesFourData_prefix S V boundary tape preparation full p hPrefix hFull hFit
  have hRef : p = ref := congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlans
  exact hRef ▸ hPrefixData

/-- The original strict Four and decoration output is already the
selected forest product on the accepted target chart. Every other
physical coordinate retains its actual measured amplitude. -/
theorem targetOriginalFour_decorated_output
    {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys)
    (h : B.MatchesFourData bits base sourceRounds π tapes keys)
    (raw : F.StrictReportArray) (hg : 2*(3*7^v) ≤ gates)
    (ref : ({i : Fin ambient // i ∉ Set.range F.originalWirePlacement} → Bool) → ℂ) :
    let ψ := fourForestState F.originalWirePlacement F.originalColumns ref
    let afterFour := (List.ofFn fun i => F.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
    let decorated := (List.ofFn fun i => F.gadgetSharedRecord i hg).foldl sharedEvalCoreStep afterFour
    let actual := B.fourReplay gates reports F.slots
    ∃ residual : QState ambient, SupportedAwayFrom (forestSelectedWires B.place FourRosterReplay.isPreparedLeaf) residual ∧
      ∀ x, decorated x = forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf actual.preparedLeaf x * residual x := by
  have hEq := B.eq_of_matchesFourData F h
  subst B
  exact F.strict_decorated_selected raw hg ref

end QSampVerif
