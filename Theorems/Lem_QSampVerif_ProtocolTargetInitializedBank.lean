import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedExtension
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalInvariant
import Theorems.Lem_QSampVerif_ProtocolTargetSeedFromRoster

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ Distillation
attribute [local irreducible] protocolScale

/-- Freeze the literal target initialization once at a passing completed
Section 10 history. The original zero packets and every future gate's
resources keep the selected placements and pads on all target paths. -/
theorem targetInitializedBank_fromAccepted_original {S : QFHEScheme} {b : ℕ}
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
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : List (Str × Str)) :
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
      let order (i : Fin (compiledTargetWord lam C).length) :=
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C (offset x).length tape)
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      let chart := targetInitialLiveGeometry v depth lam C
      B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length ∧
      B.base = (physicalBase x).length ∧ plans = protocolRosterPlansFromTape lam C (offset x).length tape ∧
      (∀ tr : List (Str × Str), past <+: tr →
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
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resource i) (support i)) ∧
      TargetResourceWithin B.place support ∧
      (∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y) ∧
      R.orders = protocolDistillationOrderTable lam C (offset x).length tape ∧
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length tape)
      B.MatchesFourData (protocolCoinPrecision μ) (physicalBase x).length
        (2*rspAttemptCount p.calibration p.modes.length p.defect+1)
        (protocolPrivatePermutation lam C (offset x).length tape)
        (protocolPreparationRunTapes lam C (offset x).length tape)
        (protocolCCZRecordedKeys S V lam C (offset x).length tape past p) := by
  intro x μ v depth first cut ambient hCut hLength hPass
  obtain ⟨hPrep,R,state,hJobs,hOrder,hAt⟩ := targetAcceptedPrior_extension hCont hMsg lam C tape past hCut hLength hPass
  rw [hFront.preparationOffset_eq_coinLen_sub lam C] at hOrder
  have hFrontLen : front.rounds x ≤ past.length := by rw [hLength,hCut]; omega
  have hThis : past <+: past := ⟨[],by simp⟩
  have hBank := (hAt past hThis).2.2.2
  obtain ⟨B,hPerm,hRoster,hOffset,hBase,hPlans,hFourData⟩ := targetAcceptedLayout_fromFront_original hFront hAuth hLayout
    (hMsg.trans hFrontMsg) lam C tape past R hFrontLen hPrep hBank
  have hDepth : 0 < depth := by
    have hμ : 0 < μ := by dsimp only [μ]; unfold protocolScale; omega
    have hPos : 0 < μ^3 := pow_pos hμ _
    apply Nat.clog_pos (by decide)
    omega
  let order (i : Fin (compiledTargetWord lam C).length) :=
    targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C (offset x).length tape)
  obtain ⟨res,support,hResource,hWithin,hSupport⟩ := targetFrozenResources_exists B R hJobs hRoster.symm hDepth state order
  obtain ⟨pads,hSeeds,hZero⟩ := targetSeedFromAcceptedRoster_forTapes hSeed v depth B.bits B.base ambient B.sourceRounds
    lam C V cut B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  refine ⟨B,R,hJobs,hDepth,state,pads,res,support,hPerm,hRoster,hOffset,hBase,hPlans,?_,hZero,hResource,hWithin,hSupport,hOrder,hFourData⟩
  intro tr hPrefix view
  obtain ⟨hAccept,hState,hRetained,hBank⟩ := hAt tr hPrefix
  have hBank' : bank view = tup [wireList (List.ofFn B.perm),tup B.roster] := by rw [hPerm,hRoster]; exact hBank
  have hCtx := hContext V lam C tape tr _ _ hBank'
  exact ⟨hAccept,hState,hRetained,hBank,hSeeds tape tr hCtx⟩

/-- Freeze the literal target initialization once at a passing completed
Section 10 history. The original zero packets and every future gate's
resources keep the selected placements and pads on all target paths. -/
theorem targetInitializedBank_fromAccepted {S : QFHEScheme} {b : ℕ}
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
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : List (Str × Str)) :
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
      let order (i : Fin (compiledTargetWord lam C).length) :=
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C (offset x).length tape)
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      let chart := targetInitialLiveGeometry v depth lam C
      B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length ∧
      B.base = (physicalBase x).length ∧ plans = protocolRosterPlansFromTape lam C (offset x).length tape ∧
      (∀ tr : List (Str × Str), past <+: tr →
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
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resource i) (support i)) ∧
      TargetResourceWithin B.place support ∧
      ∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y := by
  intro x μ v depth first cut ambient hCut hLength hPass
  obtain ⟨B,R,hJobs,hDepth,state,pads,res,support,hPerm,hRoster,hOffset,hBase,hPlans,hAt,hZero,hFrozen,hWithin,hSupport,_,_⟩ :=
    targetInitializedBank_fromAccepted_original hFront hAuth hLayout hCont hMsg hFrontMsg hContext hSeed
      lam C tape past hCut hLength hPass
  exact ⟨B,R,hJobs,hDepth,state,pads,res,support,hPerm,hRoster,hOffset,hBase,hPlans,hAt,hZero,hFrozen,hWithin,hSupport⟩

end QSampVerif.HNTest.NativeMeasurement
