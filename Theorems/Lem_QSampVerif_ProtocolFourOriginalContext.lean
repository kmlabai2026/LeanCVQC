import Theorems.Lem_QSampVerif_ProtocolFourOriginalPath

set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 2500000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ NativeRoundSerializer
open NativeFixedTranscript
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

/-- The controller's context is assembled from the literal accepted bank
and order bits read from the same verifier tape. -/
def ProtocolFourRosterContextSpec (V : ClassicalVerifier) (offset bank context : Str → Str) : Prop :=
  ∀ lam C tape tr (perm : Str) (roster : List Str),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let first := (offset x).length
    let view := V.view x tape tr
    offset x = unary first → bank view = tup [perm,tup roster] →
    context view = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
      tup roster,perm,tup ((protocolDistillationOrderTable lam C first tape).map fun bit => [bit])]

/-- All post-disclosure prefixes use one immutable roster and the
original chronological terminal pad log, including for zero CCZ roots. -/
theorem protocolFour_context_of_accepted {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec V offset bank context)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (base ambient : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let keys := protocolCCZRecordedKeys S V lam C boundary tape tr p
    let jobs := protocolPreparationJobs lam C
    let π := protocolPrivatePermutation lam C boundary tape
    let secrets := protocolDistillationOrderTable lam C boundary tape
    let roster := preparationSelectedRosterBank v base jobs
      (protocolPreparationRevealRows lam C boundary tape) copies keys
    let cut := front.rounds x
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    cut ≤ tr.length → (front.output (front.view x tape (tr.take cut))).isSome = true →
    roster.length = jobs.length ∧ (copies.map MBQCVerifierCopy.terminalRounds).sum = keys.length ∧
    (∀ w ∈ keys, w.length ≤ 2) ∧
    ∀ q : Transcript, cut ≤ q.length → q.take cut = tr.take cut →
      context (V.view x tape q) = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),
        tup roster,wireList (List.ofFn π),tup (secrets.map fun bit => [bit])] := by
  intro x μ v depth boundary plans p sourceRounds copies keys jobs π secrets roster cut hGeo hBase hWires hFit hPass
  obtain ⟨hOffset,hBank⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C tape tr base ambient
    hGeo hBase hWires hFit hPass
  refine ⟨by simp only [roster,preparationSelectedRosterBank,List.length_map,List.length_range],
    (protocolCCZRecordedKeys_length S V lam C boundary tape tr p).symm,
    fun w hw => (protocolCCZRecordedKeys_width S V lam C boundary tape tr p w hw).le,?_⟩
  intro q hFitQ hTake
  have hBankTr := protocolCCZBank_takeFront hFront hAuth hCap lam C tape tr base ambient
    hGeo hBase hWires hFit hPass
  have hPassQ : (front.output (front.view x tape (q.take cut))).isSome = true := by rwa [hTake]
  have hBankQ := protocolCCZBank_takeFront hFront hAuth hCap lam C tape q base ambient
    hGeo hBase hWires hFitQ hPassQ
  change bank (V.view x tape (q.take cut)) = bank (V.view x tape q) at hBankQ
  rw [hTake] at hBankQ
  exact hContext lam C tape q _ _ hOffset (hBankQ.symm.trans (hBankTr.trans hBank))

end QSampVerif.HNTest.NativeMeasurement
