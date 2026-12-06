import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetView
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestActualReadout
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalBoundaryPads

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 13500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

private abbrev Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (past : ℕ) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks

/-- Output labels of the literal target suffix on an original
boundary witness are decoded at the actual compiled width. -/
def protocolOriginalForestTargetOutput
    {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam past : ℕ} {C : TargetCircuit}
    (A : Boundary Vfy beforeCCZ Pprep split tracks lam C past) (tr : Transcript) : Option (O lam C) :=
  nativeOutputWord (compiledTargetCircuit lam C).outW.length (Vfy.output (Vfy.view (commonInput lam C) A.tape tr))

/-- The literal decoded target reader is zero on every extension of a
failed, completed original Section 10 raw prefix. -/
theorem protocolOriginalForestTargetOutput_reject
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam past : ℕ} {C : TargetCircuit} (P : Prover)
    (A : Boundary Vfy beforeCCZ Pprep split tracks lam C past)
    (h : ProtocolOriginalForestTargetView prior bank retained A)
    (hPrior : ∀ tr : Transcript, let x := commonInput lam C
      (Vfy.output (Vfy.view x A.tape tr)).isSome = true →
      (prior.output (prior.view x A.tape (tr.take (prior.rounds x)))).isSome = true) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let clock := st+past*Rounds
    ∀ count : ℕ, clock+count = prior.rounds x → ∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P A.next clock count a A.prior
      A.run.stateAt split tracks st (Vfy.msgBound x) τ = none →
      ∀ tr : Transcript, τ <+: tr → protocolOriginalForestTargetOutput A tr = none := by
  intro x st clock count hClock a τ hState tr hTr
  have hLength : τ.length = prior.rounds x :=
    (adaptiveResourceHistory_length P A.next clock count a A.prior).trans ((congrArg (·+count) A.length).trans hClock)
  have hRaw := h.reject hPrior τ (List.prefix_append _ _) hLength hState tr hTr
  unfold protocolOriginalForestTargetOutput
  rw [hRaw]
  rfl

/-- Both target views at the end of a paired original CCZ suffix use
the same literal target reader, because their original physical chart,
retained root pads, fresh pads, and target order fields agree. -/
theorem protocolOriginalForestTargetOutput_agree
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank context seed retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam past : ℕ} {C : TargetCircuit} (P : Prover) (hOut : C.outW.Nodup)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C)
    (hDepth : 0 < D lam C) (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (member : Roots R → CCZPublicMembers (D lam C))
    (A B : Boundary Vfy beforeCCZ Pprep split tracks lam C past)
    (hA : ProtocolOriginalForestTargetView prior bank retained A) (hB : ProtocolOriginalForestTargetView prior bank retained B)
    (hGeometry : A.run.SuffixGeometryOn B.run (past*Rounds)) (hPlace : A.layout.place = B.layout.place)
    (hOrder : ∀ i : TargetCCZIndex lam C,
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length A.tape) =
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length B.tape))
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions (V lam C)))
    (freshA freshB : TargetOriginalFreshPacket lam C → Pad (Positions (V lam C)))
    (hpA : OriginalCCZBoundaryOnPad R member A p freshA) (hpB : OriginalCCZBoundaryOnPad R member B p freshB) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let clock := st+past*Rounds
    let T := targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C
    let E := targetOriginalFreshPacketPadEquiv (V lam C) lam C
    freshA = E (T (A.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hSlots).originalRosterKeyTape.1).1 →
    freshB = E (T (B.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hSlots).originalRosterKeyTape.1).1 →
    ∀ count : ℕ, clock+count = prior.rounds x → past*Rounds+count ≤ A.run.horizon →
    ∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P A.next clock count a A.prior
      let σ := adaptiveResourceHistory P B.next clock count a B.prior
      let scope := A.run.boundaryPadSlots past (fun j : Roots A.run =>
        cczStateMembers (j.val*cczDistillationNodes (D lam C)) A.seed.verifierState)
      ∀ s t, A.run.stateAt split tracks st (Vfy.msgBound x) τ = some s →
        B.run.stateAt split tracks st (Vfy.msgBound x) σ = some t →
        A.run.OriginalBoundaryAgreement B.run past scope s t →
        nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A) (clock+count)
          (targetReadRounds lam C).length τ =
        nativeAcceptedOutputLinear P B.next (protocolOriginalForestTargetOutput B) (clock+count)
          (targetReadRounds lam C).length σ := by
  intro x st clock T E hFreshA hFreshB count hClock hHorizon a τ σ scope s t hs ht hAgreement
  have hLenA : τ.length = clock+count :=
    (adaptiveResourceHistory_length P A.next clock count a A.prior).trans (congrArg (·+count) A.length)
  have hLenB : σ.length = clock+count :=
    (adaptiveResourceHistory_length P B.next clock count a B.prior).trans (congrArg (·+count) B.length)
  have hPrefA : A.prior <+: τ := List.prefix_append _ _
  have hPrefB : B.prior <+: σ := List.prefix_append _ _
  obtain ⟨initialA,hKeysA,hViewA⟩ := hA.initial hContext hSeed τ hPrefA (hLenA.trans hClock) s hs
  obtain ⟨initialB,hKeysB,hViewB⟩ := hB.initial hContext hSeed σ hPrefB (hLenB.trans hClock) t ht
  let old (j : Roots A.run) : CCZPublicMembers (D lam C) :=
    cczStateMembers (j.val*cczDistillationNodes (D lam C)) A.seed.verifierState
  have hOld : τ.take clock = A.prior := (congrArg (fun n => τ.take n) A.length.symm).trans
    (List.prefix_iff_eq_take.mp hPrefA).symm
  have hLen : τ.length = st+(past*Rounds+count) := hLenA.trans (Nat.add_assoc _ _ _)
  have hFinal : τ.take (st+(past*Rounds+count)) = τ := List.take_of_length_le hLen.le
  have hPastState : A.run.stateAt split tracks st (Vfy.msgBound x) (τ.take (st+past*Rounds)) = some A.seed := by
    have hTake : τ.take (st+past*Rounds) = A.prior := hOld
    rw [hTake]
    exact A.state
  have hLastState : A.run.stateAt split tracks st (Vfy.msgBound x) (τ.take (st+(past*Rounds+count))) = some s := by
    rw [hFinal]
    exact hs
  have hMember (j : Roots A.run) (n : CCZTreeNode (D lam C)) (hn : n ∈ A.run.originalCCZTreePrefix past j) :
      cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState n = old j n :=
    A.run.stateAt_completedMembers past (past*Rounds+count) (Vfy.msgBound x) st split tracks τ A.seed s hLen.ge hHorizon
      (Nat.le_add_right _ _) hPastState hLastState j n hn
  have hBothFresh : freshA = freshB := funext (fun i => (hpA.freshKey i).trans (hpB.freshKey i).symm)
  have hFresh : (T (A.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hSlots).originalRosterKeyTape.1).1 =
      (T (B.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hSlots).originalRosterKeyTape.1).1 :=
    E.injective (hFreshA.symm.trans (hBothFresh.trans hFreshB))
  have hChart := NativeCCZRun.SuffixGeometryOn.selectedPhysicalInput_agree A.layout B.layout A.jobs B.jobs hDepth s t hPlace
    A.roster B.roster hAgreement
  have hPads := hGeometry.selectedPadInput_agree A.layout B.layout hSlots A.jobs B.jobs A.roster.symm B.roster.symm
    hDepth s t initialA initialB old hAgreement hMember hFresh hKeysA hKeysB
  have hOrders : (fun (i : TargetCCZIndex lam C × Fin 3) => targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length A.tape) i.2) =
      (fun (i : TargetCCZIndex lam C × Fin 3) => targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length B.tape) i.2) :=
    funext (fun i => congrFun (hOrder i.1) i.2)
  let route := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
  apply LinearMap.ext
  intro ρ
  funext z
  obtain ⟨k,rfl⟩ := route.surjective z
  have he := protocolNativeLiteralTargetReadout_eq_of_selectedInput Vfy beforeCCZ prior Pprep hContext hSeed split tracks hRuntime
    lam C hOut P A.tape B.tape τ σ ρ k A.layout B.layout A.run B.run A.jobs B.jobs hDepth s t initialA initialB
    hGeometry.perm hPads hA.perm hB.perm A.roster B.roster hChart hOrders (hLenA.trans hClock) (hLenB.trans hClock) hOffset hViewA hViewB
  let raw (w : Boundary Vfy beforeCCZ Pprep split tracks lam C past) (q : Transcript) := Vfy.output (Vfy.view x w.tape q)
  have hDecodeA := targetNativeAcceptedOutput_compiled_decode lam C P A.next (raw A) (prior.rounds x)
    (targetReadRounds lam C).length τ ρ k
  have hDecodeB := targetNativeAcceptedOutput_compiled_decode lam C P B.next (raw B) (prior.rounds x)
    (targetReadRounds lam C).length σ ρ k
  change nativeAcceptedOutput P A.next (protocolOriginalForestTargetOutput A) (clock+count) (targetReadRounds lam C).length τ ρ (route k) =
    nativeAcceptedOutput P B.next (protocolOriginalForestTargetOutput B) (clock+count) (targetReadRounds lam C).length σ ρ (route k)
  rw [hClock]
  exact hDecodeA.trans (he.trans hDecodeB.symm)

end

end QSampVerif.HNTest.NativeMeasurement
