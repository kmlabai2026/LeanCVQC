import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalRetainedReadout
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourSeed
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZTargetCut
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalLiveForestReadout

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 14700
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout TriorthogonalCCZ TrapCode CCZInjection
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The completed original Section 10 controller supplies the exact selected target columns, pad table and guarded readout at the original compiled clock. -/
theorem protocolNativeRetainedFourOutput_targetPhysical_of_controller
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str)
    (before past : Transcript) (P : Prover) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let route := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    let order (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
    let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v),
      let chart := B.selectedPhysicalInput R hJobs hDepth state
      let cb (sel : Orders lam C) (len : ℕ) := (chart.command split tracks sel gates reports (len-start)).take cap
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      B.perm = flatTrapPermutation R.π → B.roster = R.roster → offset x = unary (offset x).length →
      before <+: past → past.length = start → beforeCCZ.rounds x+R.horizon ≤ start → V.rounds x = start+count →
      R.stateAt split tracks (beforeCCZ.rounds x) cap past = some state →
      (∀ tr, before <+: tr → let view := V.view x tape tr
        let cut := R.stateAt split tracks (beforeCCZ.rounds x) cap tr
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (cut.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape tr) = cut.map (fun _ => [])) →
      ∃ initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)),
        let key := B.selectedPadInput R hJobs hDepth state initial
        (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
          ∃ L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans,
            B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
            initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
              (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) ∧
        ∀ (common : Transcript), common.length = start → ∀ (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length),
          protocolNativeRetainedFourOutput V lam C P start tape past ρ (route z) =
            if hasWidth then targetPhysicalRetainedReadout hOut split tracks P cap start common (fun s => cb s ∘ List.length)
              R.π order key (fun _ => ρ) z else 0 := by
  intro x μ v depth ambient gates reports cap start count route order hasWidth B R hJobs hDepth state chart cb plans
    hPerm hRoster hOffset hPrefix hPast hComplete hClock hState hOriginal
  obtain ⟨initial,hSeeds,hZero⟩ := targetSeedFromAcceptedRoster_forTapes hSeed v depth B.bits B.base ambient B.sourceRounds
    lam C V start B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  let key := B.selectedPadInput R hJobs hDepth state initial
  have hAtPast := hOriginal past hPrefix
  have hPass : (prior.output (prior.view x tape past)).isSome = true := by
    rw [hAtPast.2.2,hState]
    rfl
  have hActual (tr : Transcript) (hTr : past <+: tr) :
      let view := V.view x tape tr
      (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
      R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
      retained view = encOpt (some state.verifierState.code) ∧
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial) := by
    intro view
    have ht : tr.take start = past := hPast ▸ (List.prefix_iff_eq_take.mp hTr).symm
    have hS : R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state := by
      rw [← R.stateAt_take_completed split tracks (beforeCCZ.rounds x) cap start tr hComplete (hPast ▸ hTr.length_le),ht]
      exact hState
    obtain ⟨hBank,hRetained,_⟩ := hOriginal tr (hPrefix.trans hTr)
    have hBank' : bank view = tup [wireList (List.ofFn B.perm),tup B.roster] := by rw [hPerm,hRoster]; exact hBank
    refine ⟨by rwa [ht],hS,?_,hBank,hSeeds tape tr (hContext V lam C tape tr _ _ hBank')⟩
    rw [hRetained,hS]
    rfl
  refine ⟨initial,fun q => ?_,?_⟩
  · obtain ⟨L,_,hBank,_,hPad⟩ := hZero q
    exact ⟨L,hBank,hPad⟩
  intro common hCommon ρ z
  let actual (tr : Transcript) := (V.next (V.view x tape tr)).take cap
  let answer (tr : Transcript) := V.output (V.view x tape tr)
  let outputWidth := (compiledTargetCircuit lam C).outW.length
  let decode (tr : Transcript) := (answer tr).bind (fun s => nativeOutputWord outputWidth (some s))
  have hDecode : decode = fun tr => nativeOutputWord outputWidth (answer tr) := by
    funext tr
    cases h : answer tr <;> simp [decode,h,nativeOutputWord]
  have hCount : V.rounds x-start = count := by rw [hClock,Nat.add_sub_cancel_left]
  change nativeAcceptedOutput P actual decode start (V.rounds x-start) past ρ (route z) = _
  rw [hCount,hDecode,targetNativeAcceptedOutput_compiled_decode lam C P actual answer start count past ρ z]
  have hRead := protocolNativeLiteralTargetReadout_physicalRetained V beforeCCZ prior Pprep hContext hSeed split tracks hRuntime
    lam C hOut tape past P ρ B R hJobs hDepth state initial hPerm hRoster hPast hOffset hActual z
  change nativeAcceptedOutput P actual answer start count past ρ (List.ofFn z) =
    (if hasWidth then targetPhysicalRetainedReadout hOut split tracks P cap start past (fun sel => cb sel ∘ List.length)
      R.π order key (fun _ => ρ) z else 0) at hRead
  have hRelate := targetPhysicalRetainedReadout_prefix_eq_of_length hOut split tracks P cap start past common
    (hPast.trans hCommon.symm) cb R.π order key
  rwa [hRelate] at hRead

/-- Evaluate the exact clean original forest survivor in the literal target suffix under the same retained rectangular operator and target pad bank. -/
theorem protocolNativeRetainedFourOutput_cleanForestTarget
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str)
    (before past : Transcript) (P : Prover) :
    let x := commonInput lam C
    let v := TargetOriginalCodeLevel lam C
    let depth := TargetOriginalTreeDepth lam C
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let route := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    let order (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
    let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v),
      let chart := B.selectedPhysicalInput R hJobs hDepth state
      let cb (sel : Orders lam C) (len : ℕ) := (chart.command split tracks sel gates reports (len-start)).take cap
      B.perm = flatTrapPermutation R.π → B.roster = R.roster → offset x = unary (offset x).length →
      before <+: past → past.length = start → beforeCCZ.rounds x+R.horizon ≤ start → V.rounds x = start+count →
      R.stateAt split tracks (beforeCCZ.rounds x) cap past = some state →
      (∀ tr, before <+: tr → let view := V.view x tape tr
        let cut := R.stateAt split tracks (beforeCCZ.rounds x) cap tr
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (cut.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape tr) = cut.map (fun _ => [])) →
      ∀ (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports),
        let F := B.fourReplay gates reports hSlots
        let fresh := (targetOriginalFourPadBanksEquiv v depth lam C F.originalRosterKeyTape.1).1
        ∃ initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)),
          let key := B.selectedPadInput R hJobs hDepth state initial
          fresh.targetInput (fun j => (key.ccz j).1) = key ∧
          ∀ (common : Transcript), common.length = start →
            ∀ (record : TargetStrictDecodedTape lam C) (η : TargetInitialOutside chart → ℂ)
              (K : Matrix (Qubits P.n) (Qubits ambient) ℂ) (z : Qubits C.outW.length),
              let b := record.padRefinement order
              let φ := targetOriginalLiveForestColumn B R hJobs hDepth state initial hSlots b.order η
              let G := K * targetOriginalInitialPlacement chart hOut split tracks η
              let ψ := G *ᵥ key.initialCipherColumn hOut R.π split tracks b 1 (fun _ : Unit => 1)
              protocolNativeRetainedFourOutput V lam C P start tape past (amplitudeDensity (K *ᵥ φ)) (route z) =
                if hasWidth then targetPhysicalRetainedReadout hOut split tracks P cap start common (fun s => cb s ∘ List.length)
                  R.π order key (fun _ => amplitudeDensity ψ) z else 0 := by
  intro x v depth ambient gates reports cap start count route order hasWidth B R hJobs hDepth state chart cb
    hPerm hRoster hOffset hPrefix hPast hComplete hClock hState hOriginal hSlots F fresh
  obtain ⟨initial,hZero,hRead⟩ := protocolNativeRetainedFourOutput_targetPhysical_of_controller V beforeCCZ prior Pprep
    hContext hSeed split tracks hRuntime lam C hOut tape before past P B R hJobs hDepth state hPerm hRoster hOffset
    hPrefix hPast hComplete hClock hState hOriginal
  let key := B.selectedPadInput R hJobs hDepth state initial
  refine ⟨initial, B.actualFourPadBanks_targetInput hSlots R hJobs hRoster.symm hDepth state initial hZero,?_⟩
  intro common hCommon record η K z b φ G ψ
  have hPlace := (targetOriginalLiveForestColumn_placed B R hJobs hDepth state initial hOut split tracks b
    hPerm hRoster hSlots η hZero).2 P.n K
  have hOut := hRead common hCommon (amplitudeDensity (K *ᵥ φ)) z
  change K *ᵥ φ = ψ at hPlace
  rw [hPlace] at hOut
  rw [hPlace]
  exact hOut

end QSampVerif.HNTest.NativeMeasurement
