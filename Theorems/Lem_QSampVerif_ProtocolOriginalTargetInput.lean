import Theorems.Lem_QSampVerif_ProtocolTargetInitializedBank
import Theorems.Lem_QSampVerif_ProtocolPreparedTargetReportFamily

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open RealCompilerLayout TrapCode TriorthogonalCCZ Distillation
attribute [local irreducible] protocolScale

/-- Read the actual accepted original preparation and Section 10 logs
once. Any core branch with their exact joint packet state supplies the
same original target continuation input. -/
theorem originalTargetCoreInput_fromAccepted {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCont : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let first := beforeCCZ.rounds x
    let cut := prior.rounds x
    let ambient := (Pprep lam C).n
    cut = front.rounds x+1+protocolThroughCCZRounds lam C →
    past.length = cut → (prior.output (prior.view x tape past)).isSome = true →
    ∃ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let orders (i : Fin (compiledTargetWord lam C).length) :=
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C (offset x).length tape)
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      let chart := targetInitialLiveGeometry v depth lam C
      B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length ∧
      B.base = (physicalBase x).length ∧ plans = protocolRosterPlansFromTape lam C (offset x).length tape ∧
      (∀ tr : Transcript, past <+: tr →
        let view := V.view x tape tr
        (prior.output (prior.view x tape (tr.take cut))).isSome = true ∧
        R.stateAt split tracks first (V.msgBound x) tr = some state ∧
        retained view = encOpt (some state.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup (chart.rows B.place pads)) ∧
      (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans) (hLeaf : 0 < L.selected.length),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          (∀ j, B.place (chart.place (q,j)) = preparationLeafPacket L ⟨0,hLeaf⟩ ⟨0,by decide⟩ j) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) ∧
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (orders i) (resource i) (support i)) ∧
      TargetResourceWithin B.place support ∧
      (∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y) ∧
      ∀ φ : QState ambient, TargetInitializedJoint B.place resource support R.π pads φ →
        OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape past φ := by
  intro x μ v depth first cut ambient hCut hLen hPass
  obtain ⟨B,R,hJobs,hDepth,state,pads,res,support,hPerm,hRoster,hOffset,hBase,hPlans,hAt,hZero,hFrozen,hWithin,hSupport⟩ :=
    targetInitializedBank_fromAccepted hFront hAuth hLayout hCont hMsg hFrontMsg hContext hSeed lam C tape past hCut hLen hPass
  refine ⟨B,R,hJobs,hDepth,state,pads,res,support,hPerm,hRoster,hOffset,hBase,hPlans,hAt,hZero,hFrozen,hWithin,hSupport,?_⟩
  intro φ hJoint
  exact ⟨B,R,state,hJobs,hDepth,pads,res,support,hPerm,hRoster,hOffset,hAt,hFrozen,hWithin,hSupport,hJoint⟩

end QSampVerif.HNTest.NativeMeasurement
