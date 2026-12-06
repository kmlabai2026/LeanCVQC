import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourDisclosureTransport

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection FourOriginalClearFrontier
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- On the two physical passing paths, the original private tapes may
vary in their spent Four pad coordinates. The authenticated disclosure
and the original CCZ and target actors give exactly the same later effect. -/
theorem protocolNativeOriginalFour_sharedSuffix_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank fourContext bounds : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCapV : V.msgBound = beforeCCZ.msgBound) (hCapFront : beforeCCZ.msgBound = front.msgBound)
    (hFourContext : ProtocolFourRosterContextSpec beforeCCZ offset bank fourContext)
    (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (reference leftTape rightTape : Str) (historyL historyR disclosedL disclosedR representative : Transcript)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hReadout : ∀ l r : Transcript,
      ProtocolNativeRetainedFourReadoutSpec S b front beforeCCZ prior V Pprep suffix offset physicalBase
        fourContext bounds family lam C P leftTape rightTape disclosedL disclosedR l r) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let jobs := protocolPreparationJobs lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let recorded (tape : Str) (q : Transcript) := protocolCCZRecordedKeys S V lam C boundary tape q p
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs depth
    let endFour := start+N
    let width := FourRosterReplay.originalRosterWidth jobs v
    leftTape.drop boundary = reference.drop boundary → rightTape.drop boundary = reference.drop boundary →
    historyL.length = cut → historyR.length = cut →
    (front.output (front.view x leftTape historyL)).isSome = true →
    (front.output (front.view x rightTape historyR)).isSome = true →
    historyL <+: disclosedL → historyR <+: disclosedR →
    disclosedL.length = start → disclosedR.length = start → representative.length = start →
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (L : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes (recorded leftTape historyL))
      (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes (recorded rightTape historyR))
      (pub : Transcript → Str) (path : Path P start N)
      (css : ∀ j : FourJobs jobs, AddSubgroup (Fin (width j) → ZMod 2)),
      (∀ u w : Transcript, u.length = w.length → pub u = pub w) →
      (∀ j : Fin jobs.length, jobs[j] = .ccz → ∀ i : Fin (jobs[j].realCopies depth),
        L.originalLeafPads j i.val = R.originalLeafPads j i.val) →
      L.originalRosterKeyTape.1 = R.originalRosterKeyTape.1 →
      (∀ (j : FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
        let u := FourRosterReplay.originalRosterJobIndex jobs j
        preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
          supportedCSSReport (css j) y) →
      (∀ (j : FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
        let u := FourRosterReplay.originalRosterJobIndex jobs j
        preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
          supportedCSSReport (css j) y) →
      let packet := FourRosterReplay.originalRosterReadPath P pub start (beforeCCZ.msgBound x) representative path css
      packet.passes 0 N (fourOriginalRosterMeasuredEquiv width L.originalRosterKeyTape.2) →
      packet.passes 0 N (fourOriginalRosterMeasuredEquiv width R.originalRosterKeyTape.2) →
      protocolNativeRetainedFourOutput V lam C P endFour leftTape (adaptiveResourceHistory P pub start N path disclosedL) =
        protocolNativeRetainedFourOutput V lam C P endFour rightTape (adaptiveResourceHistory P pub start N path disclosedR) := by
  intro x μ v depth bits boundary base ambient jobs gates reports p sourceRounds π tapes recorded cut start N endFour width
    hSuffixL hSuffixR hLenHistoryL hLenHistoryR hFrontL hFrontR hPrefixL hPrefixR hDisclosedL hDisclosedR hRep hFinish hTarget
    L R pub path css hPub hLeaf hRoot hCSSL hCSSR packet hPassL hPassR
  obtain ⟨A,hAcceptL,hPermL,hPlaceL,hLeafL,hSecretL,hKeyL,hCtxL⟩ :=
    FourRosterReplay.of_disclosed_at_sharedSuffix hFront hAuth hLayout hCapV hCapFront hFourContext
      lam C leftTape reference historyL disclosedL hSuffixL hLenHistoryL hFrontL hPrefixL L
  obtain ⟨B,hAcceptR,hPermR,hPlaceR,hLeafR,hSecretR,hKeyR,hCtxR⟩ :=
    FourRosterReplay.of_disclosed_at_sharedSuffix hFront hAuth hLayout hCapV hCapFront hFourContext
      lam C rightTape reference historyR disclosedR hSuffixR hLenHistoryR hFrontR hPrefixR R
  have hOrder := (protocolPreparationPrivateData_eq_of_drop lam C boundary boundary leftTape rightTape le_rfl
    (hSuffixL.trans hSuffixR.symm)).2.2.2
  have hWidth : 2*(3*7^v) ≤ gates :=
    (Nat.mul_le_mul_right (3*7^v) (by decide : 2 ≤ 195)).trans (protocolCCZStaticSlots_fit lam C).1
  refine L.originalRosterReadout_eq_of_disclosedTransport (front := front) (beforeCCZ := beforeCCZ) (V := V)
    R A B hPermL hPermR hPlaceL hPlaceR hLeafL hLeafR hSecretL hSecretR hKeyL hKeyR
    P pub representative disclosedL disclosedR leftTape rightTape path css hPub hRep hDisclosedL hDisclosedR
    (FourRosterReplay.original_rounds lam C) hLeaf hRoot hCSSL hCSSR hPassL hPassR ?_
  · intro hBank l r hl hr hll hrr hValidL hValidR
    exact hReadout l r A B hBank hOrder hFinish hTarget hBounds hWidth hDisclosedL hDisclosedR hl hr hll hrr hAcceptL hAcceptR
      (fun tr h => hCtxL tr (hl.trans h)) (fun tr h => hCtxR tr (hr.trans h)) hValidL hValidR

end QSampVerif.HNTest.NativeMeasurement
