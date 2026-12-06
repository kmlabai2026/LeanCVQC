import Theorems.Lem_QSampVerif_ProtocolSelectedTerminalEffect

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- Original accepting continuations on the common private roster tape
have the same guarded linear readout whenever the selected original
leaf records agree in the common graph chart. -/
theorem protocolNativeTargetCutOutput_of_commonSelectedTerminalKeys {O : Type*} [Fintype O] [DecidableEq O]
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
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (decode : Str → Option O)
    (lam : ℕ) (C : TargetCircuit) (referenceTape leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let prep := front.rounds x
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary referenceTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    left.length = prep → right.length = prep →
    (front.output (front.view x leftTape left)).isSome = true →
    (front.output (front.view x rightTape right)).isSome = true →
    leftTape.drop boundary = referenceTape.drop boundary → rightTape.drop boundary = referenceTape.drop boundary →
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p) →
    protocolNativeTargetCutOutput front prior V P lam C leftTape prep left decode =
      protocolNativeTargetCutOutput front prior V P lam C rightTape prep right decode := by
  intro x prep boundary plans p copies jobs reveals v hLeft hRight hPassL hPassR hTapeL hTapeR hPads
  have hPlans : protocolRosterPlansFromTape lam C boundary leftTape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary leftTape referenceTape le_rfl hTapeL
  obtain ⟨_,hReveals,_,_⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary
    leftTape referenceTape le_rfl hTapeL
  have hNative := protocolNativeTargetCutOutput_of_selectedTerminalKeys hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hFrontMsg hClocks hNextPrior hAcceptPrior P decode lam C leftTape rightTape left right
    hLeft hRight hPassL hPassR (hTapeL.trans hTapeR.symm)
  let property (q : List MBQCCopyPlan) (reveals : List PreparationRevealRow) :=
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length q
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) q
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p)
  exact hNative (Eq.mpr (congrArg₂ property hPlans hReveals) hPads)

end QSampVerif.HNTest.NativeMeasurement
