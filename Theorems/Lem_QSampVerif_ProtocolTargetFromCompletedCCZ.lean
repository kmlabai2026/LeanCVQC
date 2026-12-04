import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourHandoff
import Theorems.Lem_QSampVerif_ProtocolPreparedTargetReportFamily

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation RealCompilerLayout

attribute [local irreducible] protocolScale Fintype.equivFin

/-- The authenticated bank and literal final CCZ replay uniquely fix
the target's initialized key state. A physical product law on those
same resources gives the input of the original target verifier and
preserves the accompanying physical branch property. -/
theorem originalTargetCoreInput_fromCompletedCCZ {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCont : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (lam : ℕ) (C : TargetCircuit) (tape referenceTape : Str) (past full : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let jobs := protocolPreparationJobs lam C
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C → full.length = prior.rounds x →
    (prior.output (prior.view x tape full)).isSome = true → past <+: full → front.rounds x ≤ past.length →
    protocolRosterPlansFromTape lam C boundary tape = plans →
    ∀ (F : FourRosterReplay v depth bits base ambient start gates reports (protocolPrivatePermutation lam C boundary tape) jobs
      (protocolPreparationRunTapes lam C boundary tape) (protocolCCZRecordedKeys S V lam C boundary tape past p))
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = jobs) (state : NativeCCZKeyState v),
    R.orders = protocolDistillationOrderTable lam C boundary tape →
    bank (V.view x tape full) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
    R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) full = some state →
    ∀ (φ : QState ambient) (property : Prop),
    let order (i : Fin (compiledTargetWord lam C).length) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C boundary tape)
    (∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hDepth : 0 < depth) (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      B = F.targetAcceptedLayout → B.perm = flatTrapPermutation R.π → B.roster = R.roster →
      (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds
          (preparationRosterPlans v depth B.bits B.perm jobs B.tapes),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resource i) (support i)) →
      TargetResourceWithin B.place support →
      (∀ i (a d : Qubits ambient), (∀ w ∈ support i, a w = d w) → resource i a = resource i d) →
      TargetInitializedJoint B.place resource support R.π pads φ ∧ property) →
    OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape full φ ∧ property := by
  intro x μ v depth bits boundary plans p start base ambient gates reports jobs hClock hLen hAccept hPrefix hPast hPlans
    F R hJobs state hOrders hBank hState φ property order hPhysical
  obtain ⟨A,T,hTJobs,hDepth,final,pads,resource,support,hPerm,hRoster,hOffset,_,_,hView,hZero,hFrozen,hWithin,hSupport,hOrder,hData⟩ :=
    targetInitializedBank_fromAccepted_original hFront hAuth hLayout hCont hMsg hFrontMsg hContext hSeed
      lam C tape full hClock hLen hAccept
  have hThis : full <+: full := ⟨[],List.append_nil _⟩
  have hAt := hView full hThis
  have hRun : T = R := T.eq_of_serialized_bank R (hTJobs.trans hJobs.symm) (hOrder.trans hOrders.symm) (hAt.2.2.2.1.symm.trans hBank)
  subst T
  have hFinal : final = state := Option.some.inj (hAt.2.1.symm.trans hState)
  subst final
  have hOriginal := TargetAcceptedLayout.matchesFourData_disclosure (V := V) (physicalBase := physicalBase)
    hFront lam C tape referenceTape past full A hPrefix hPast hPlans hData
  have hLayoutEq : A = F.targetAcceptedLayout := A.eq_of_matchesFourData F hOriginal
  have hJoint : TargetInitializedJoint A.place resource support R.π pads φ ∧ property := by
    refine hPhysical A hDepth pads resource support hLayoutEq hPerm hRoster ?_ hFrozen hWithin hSupport
    intro q
    obtain ⟨L,_,hBank,_,hPad⟩ := hZero q
    exact ⟨L,hBank,hPad⟩
  exact ⟨⟨A,R,state,hJobs,hDepth,pads,resource,support,hPerm,hRoster,hOffset,hView,hFrozen,hWithin,hSupport,hJoint.1⟩,hJoint.2⟩

end QSampVerif.HNTest.NativeMeasurement
