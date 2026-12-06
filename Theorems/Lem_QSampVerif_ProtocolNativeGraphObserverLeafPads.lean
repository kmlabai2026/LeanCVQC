import Theorems.Lem_QSampVerif_ProtocolOriginalGraphLeafPadQuotient
import Theorems.Lem_QSampVerif_ProtocolNativeGraphObserverContinuation

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 12700

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ RSPMBQCSharedReplay
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolPreparationFrontSetup originalGraphBinaryPads protocolCCZRecordedKeys

/-- On any two complete accepted original histories with the same
private roster, the selected binary graph pads determine the entire
later linear readout on arbitrary incoming ciphertext densities. -/
theorem protocolNativeTargetCutOutput_of_commonSelectedGraphPads {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (decode : Str → Option O)
    (lam : ℕ) (C : TargetCircuit) (referenceTape leftTape rightTape : Str)
    (beforeL beforeR tailL tailR : Transcript) (logL logR : RSPAttemptLog)
    {base ambient gates reports : ℕ} {recorded : List Str} :
    let x := commonInput lam C
    let prep := front.rounds x
    let boundary := (offset x).length
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let coinBits := protocolCoinPrecision μ
    let π := protocolPrivatePermutation lam C boundary referenceTape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary referenceTape
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let keys (tape : Str) (log : RSPAttemptLog) := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let padsL := originalGraphBinaryPads plans (keys leftTape logL) (mbqcMaskTape leftTape bits m) front x tailL
    let padsR := originalGraphBinaryPads plans (keys rightTape logR) (mbqcMaskTape rightTape bits m) front x tailR
    let left := beforeL++tailL
    let right := beforeR++tailR
    ∀ (R : FourRosterReplay v depth coinBits base ambient start gates reports π jobs tapes recorded),
    leftTape.drop boundary = referenceTape.drop boundary → rightTape.drop boundary = referenceTape.drop boundary →
    beforeL.length = start → beforeR.length = start → left.length = prep → right.length = prep →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) leftTape (beforeL.map fun row => row.2.take (V.msgBound x)) = logL →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) rightTape (beforeR.map fun row => row.2.take (V.msgBound x)) = logR →
    (front.output (front.view x leftTape left)).isSome = true → (front.output (front.view x rightTape right)).isSome = true →
    padsL ∘ R.originalRosterTerminalByLeaf = padsR ∘ R.originalRosterTerminalByLeaf →
    protocolNativeTargetCutOutput front prior V P lam C leftTape prep left decode =
      protocolNativeTargetCutOutput front prior V P lam C rightTape prep right decode := by
  intro x prep boundary μ v depth coinBits π jobs tapes plans p N start bits m keys padsL padsR left right R
    hSameL hSameR hLengthL hLengthR hLeft hRight hLogL hLogR hPassL hPassR hPad
  apply protocolNativeTargetCutOutput_of_commonSelectedTerminalKeys hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hCap hClocks hNextPrior hAcceptPrior P decode lam C referenceTape leftTape rightTape left right
    hLeft hRight hPassL hPassR hSameL hSameR
  exact protocolOriginalGraph_selectedTerminalKeys_of_leafPads S front V lam C boundary referenceTape leftTape rightTape p
    beforeL beforeR tailL tailR logL logR hCap R hSameL hSameR hLengthL hLengthR hLogL hLogR hPad

end QSampVerif.HNTest.NativeMeasurement
