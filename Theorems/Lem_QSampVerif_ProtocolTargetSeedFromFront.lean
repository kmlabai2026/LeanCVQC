import Theorems.Lem_QSampVerif_ProtocolTargetSeedFromRoster
import Theorems.Lem_QSampVerif_ProtocolCCZFrontAcceptedLayout

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode

attribute [local irreducible] protocolScale

/-- The preparation verdict provides the actual target's typed
initial chart and mask table. The construction uses only the original
preparation clock and thus applies also to an H-only target. -/
theorem targetLiveSeed_fromAcceptedFront {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier} {start : Str → ℕ}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hContext : TargetFrontContextSpec start bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (base ambient : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary tape
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let π := protocolPrivatePermutation lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let recorded := protocolCCZRecordedKeys S V lam C boundary tape tr p
    let hLen : jobs.length = tapes.length := (protocolPreparationRunTapes_length lam C boundary tape).symm
    let hKeys := (protocolCCZRecordedKeys_length S V lam C boundary tape tr p).ge
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base →
    ∀ (hData : base+mbqcPlanVertices plans ≤ ambient),
    front.rounds x ≤ tr.length →
    (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
    let global := preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes recorded hLen hData hKeys
    ∃ pads : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v),
      seed (V.view x tape tr) = tup ((targetInitialLiveGeometry v depth lam C).rows global pads) := by
  intro x μ v depth bits boundary jobs tapes plans π p sourceRounds recorded hLen hKeys hGeo hBase hData hRounds hAccept global
  obtain ⟨_,hBank⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C tape tr base ambient hGeo hBase hData hRounds hAccept
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let reveals := protocolPreparationRevealRows lam C boundary tape
  let roster := preparationSelectedRosterBank v base jobs reveals copies recorded
  have hCtx := hContext V lam C tape tr (wireList (List.ofFn π)) roster hBank
  have hDigits (d : Str) (hd : d ∈ recorded) : d.length ≤ 2 :=
    (protocolCCZRecordedKeys_width S V lam C boundary tape tr p d hd).le
  exact targetSeedFromAcceptedRoster hSeed v depth bits base ambient sourceRounds lam C V tape tr (start x) π tapes recorded
    hLen hData hKeys hDigits hCtx

end QSampVerif.HNTest.NativeMeasurement
