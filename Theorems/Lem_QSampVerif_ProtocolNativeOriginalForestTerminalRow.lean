import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetData
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestTargetRow
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadView
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalAmbientExterior

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 13500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection FourRosterReplay CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C → Pad (Positions (V lam C))
private abbrev Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (past : ℕ) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks

private theorem terminalMember
    {v d ambient lam k start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (A : OriginalCCZBoundaryRealization v d ambient lam C Vfy x start gates reports k split tracks)
    (hLast : k = A.run.nodes) (j : Roots A.run) (n : CCZTreeNode d) :
    A.member j n = cczStateMembers (j.val*cczDistillationNodes d) A.seed.verifierState n := by
  have hn : (A.run.literalForestNodeEquiv (j,n)).val < k :=
    (A.run.literalForestNodeEquiv (j,n)).isLt.trans_le hLast.ge
  exact (A.frontier.usedMembers j n hn).symm

/-- A completed genuine original CCZ boundary supplies both the
literal target view and the exact normalized physical target row for
its live forest ket and unaltered retired exterior. -/
theorem protocolOriginalForestTargetData_terminalRow
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank context seed retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam past : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C)
    (A : Boundary Vfy beforeCCZ Pprep split tracks lam C past) (fresh : Fresh lam C)
    (h : ProtocolOriginalForestTargetData prior bank retained offset place orders slots A fresh)
    (hLast : past = A.run.nodes) (hDepth : 0 < D lam C) :
    let x := commonInput lam C
    let R := A.run
    let B := A.layout
    let ambient := (Pprep lam C).n
    let start := prior.rounds x
    let cap := Vfy.msgBound x
    let v := V lam C
    let d := D lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let chart := B.selectedPhysicalInput R A.jobs hDepth A.seed
    let geom := R.targetOriginalCCZForestPlace B A.jobs A.roster hDepth A.seed
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes A.member)
    let freshPlace := targetOriginalFreshPacketPlacement B R A.jobs A.roster hDepth A.seed
    let plans := preparationRosterPlans v d B.bits B.perm (Jobs lam C) B.tapes
    A.prior.length = start ∧
    ∃ initial : RegisterKeys v (Width lam C),
      (∀ q : Fin (Width lam C), ∃ K : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans,
        B.roster[q.val]? = some (distillationKeyRecords (K.distillationBank B.keys)) ∧
        initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
          (K.distillationBank B.keys) 0 d ⟨0,by decide⟩) ∧
      (∀ tr, A.prior <+: tr → let view := Vfy.view x A.tape tr
        (prior.output (prior.view x A.tape (tr.take start))).isSome = true ∧
        R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some A.seed ∧
        retained view = encOpt (some A.seed.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v d lam C).rows B.place initial)) ∧
      ∀ (fault : Roots R → Fin (14^d) → Bool) (clear : Roots R → MagicSource d → RegisterBasis v 3 → ℂ)
        (hFault : ∀ j, (Finset.univ.filter (fun l => fault j l = true)).card < 2^d)
        (hClear : R.OriginalCCZForestClearInvariant fault R.nodes clear)
        (retired : Roots R → QState ambient) (blank : QState ambient)
        (hRetired : ∀ j, (R.originalCCZReplayBlock B A.jobs j).TreeResidueSupported (A.member j)
          (R.originalCCZTreePrefix R.nodes j) (retired j))
        (hBlank : SupportedAwayFrom (Set.range final) blank)
        (record : TargetStrictDecodedTape lam C) (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ),
        let ξ := R.originalCCZForestExterior final retired blank
        let η := targetOriginalAmbientExterior chart (fun x => (∏ j, retired j x) * blank x)
        let b := record.padRefinement (fun p => orders p.1 p.2)
        let key := B.selectedPadInput R A.jobs hDepth A.seed initial
        let G := K * targetOriginalInitialPlacement chart hOut split tracks η
        let φ := R.originalCCZForestPureKet B A.jobs R.nodes A.member gates reports slots clear (A.physicalPad fresh)
          B.originalTargetCCZOrder freshPlace retired blank
        let Ω := nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)
        let E := ambientPacketBasis final
        amplitudeDensity (K *ᵥ φ) =
          amplitudeDensity (G *ᵥ key.initialCipherColumn hOut R.π split tracks b 1 (fun _ : Unit => 1)) ∧
        refMass Ω G = refMass ((liveReference _ (amplitudeDensity ξ)).submatrix E E) K := by
  intro x R B ambient start cap v d gates reports chart geom final freshPlace plans
  let hMem (j : Roots R) := terminalMember A hLast j (cczTreeRoot hDepth)
  have hLength : A.prior.length = start := A.length.trans ((congrArg (fun n => beforeCCZ.rounds x+n*cczDistillationNodeRounds)
    hLast).trans h.clock)
  obtain ⟨initial,hKeys,hView⟩ := h.view.initial hContext hSeed A.prior (List.prefix_refl _) hLength A.seed A.state
  refine ⟨hLength,initial,hKeys,hView,?_⟩
  intro fault clear hFault hClear retired blank hRetired hBlank record n K
  have hFront : R.OriginalCCZForestFrontier B A.jobs A.member A.keys R.nodes A.seed := hLast ▸ A.frontier
  have hPadRoot (j : Roots R) (i : Fin 3) :
      A.physicalPad fresh (.inl (j,(cczTreeRoot hDepth).retainedPacket (A.member j) i)) =
        A.keys j (.inr (cczTreeRoot hDepth)) i := by
    have hLive : Sum.inr (cczTreeRoot hDepth) ∈ cczLiveSources (R.originalCCZTreePrefix R.nodes j) := by
      rw [R.originalCCZTreePrefix_complete j,cczLiveSources_root hDepth]
      exact Finset.mem_singleton_self _
    let live (k : ℕ) : Prop := Sum.inr (cczTreeRoot hDepth) ∈ cczLiveSources (A.run.originalCCZTreePrefix k j)
    have hAtCut : live past := (congrArg live hLast).mpr hLive
    exact A.physicalPad_live fresh j (.inr (cczTreeRoot hDepth)) hAtCut i
  have hFresh (p : TargetOriginalFreshPacket lam C) : A.physicalPad fresh (.inr p) =
      targetOriginalFreshPacketPadEquiv v lam C
        (targetOriginalFourPadBanksEquiv v d lam C (B.fourReplay gates reports slots).originalRosterKeyTape.1).1 p :=
    congrFun h.fresh_eq p
  have hRow := R.originalCCZForestPureKet_targetRow B A.jobs A.roster hDepth A.seed slots hOut split tracks h.view.perm
    A.member A.keys hFront fault clear hFault hClear (A.physicalPad fresh) hPadRoot initial retired blank hRetired
    record K hFresh hKeys hBlank hMem
  have hExterior := R.originalCCZForestExterior_target_column B A.jobs A.roster hDepth A.seed
    A.member retired blank hRetired hMem hBlank
  dsimp only at hRow hExterior
  rw [hExterior] at hRow
  rw [← h.layout_orders]
  exact hRow

end

end QSampVerif.HNTest.NativeMeasurement
