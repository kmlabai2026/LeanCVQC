import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartDensity
import Theorems.Lem_QSampVerif_ProtocolCCZControllerFromGraphFour
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPassingCCZ

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15300
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup
  protocolPrivatePermutation protocolPreparationRunTapes protocolCCZRecordedKeys

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) := Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- The original recorded CCZ prefix and the same normalized row of
the prepared forest used to start its native replay. -/
def ProtocolNativeGraphFourForestEntry
    {beforeCCZ prior Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    (B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C)
    (columns : Cols lam C) (fault : Fault lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C) : Prop :=
  let x := commonInput lam C
  let first := beforeCCZ.rounds x
  let cap := Vfy.msgBound x
  let F := B.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hSlots
  ∃ (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (hJobs : R.jobs = Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C),
    let seed := NativeCCZKeyState.initial (Pprep lam C).n R.nodes
    let marked (j : Roots R) := fault (R.originalCCZForestStartJobIndex hJobs j)
    let keys (j : Roots R) := Sum.elim (R.originalCCZForestLeaf B hJobs j) (fun _ => fun _ => ⟨0,0⟩)
    let cols := originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns
    let startWeight := R.originalCCZForestStartGraphWeight hJobs columns
    R.horizon = protocolCCZDistillationRounds lam C ∧ R.orders = FourRosterReplay.secrets B.tapes ∧
    B.perm = flatTrapPermutation R.π ∧ R.stateAt split tracks first cap past = some seed ∧
    (∀ q : Transcript, past <+: q →
      let view := Vfy.view x tape q
      let current := R.stateAt split tracks first cap q
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
      retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
      prior.output (prior.view x tape q) = current.map (fun _ => []) ∧
      ∀ h : q.length-first < R.horizon,
        Vfy.next view = (current.map (R.command split tracks (q.length-first)
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD []) ∧
    0 ≤ startWeight ∧
    ∃ leaf : Roots R → Fin (14^D lam C) → RegisterBasis (V lam C) 3 → ℂ,
      R.OriginalCCZForestClearInvariant marked 0
        (fun j => Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) ∧
      ∀ (member : Roots R → CCZPublicMembers (D lam C)),
        R.OriginalCCZForestFrontier B hJobs member keys 0 seed ∧
        ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits (Pprep lam C).n) ℂ),
          amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher cols) =
            startWeight • amplitudeDensity (G *ᵥ R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth seed leaf)

/-- An actual accepted decoration record determines the live original
CCZ prefix, normalization, and guarded continuation in one witness. -/
theorem protocolNativeGraphFourForestEntry
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context targetSeed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : Vfy.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (hSeed : TargetInitialFromViewSpec context targetSeed)
    (lam : ℕ) (C : TargetCircuit) (tape reference : Str) (graph disclosed past : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := V lam C
    let d := D lam C
    let cut := front.rounds x
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary reference
    let prepared := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let sourceRounds := 2*rspAttemptCount prepared.calibration prepared.modes.length prepared.defect+1
    let bits := protocolCoinPrecision μ
    let base := (physicalBase x).length
    let keys := protocolCCZRecordedKeys S Vfy lam C boundary tape graph prepared
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    tape.drop boundary = reference.drop boundary →
    graph.length = cut → (front.output (front.view x tape graph)).isSome = true →
    graph <+: disclosed → disclosed.length = cut+1 →
    disclosed <+: past → past.length = begin →
    (beforeCCZ.output (beforeCCZ.view x tape past)).isSome = true →
    prior.rounds x = begin+count →
    (∀ q : Transcript, q.length < prior.rounds x → Vfy.next (Vfy.view x tape q) = prior.next (prior.view x tape q)) →
    ∀ (F : FourRosterReplay v d bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (Jobs lam C) tapes keys)
      (columns : Cols lam C) (fault : Fault lam C),
    (∀ i l, fault i l = false →
      let a := originalCCZRosterJobIndex (Jobs lam C) i
      ∃ c : ℂ, columns a (originalCCZRosterLeafIndex d i l) =
        c • (Jobs lam C)[a].plainResourceColumn v (F.originalJobSecret a) π) →
    ProtocolNativeGraphFourForestEntry (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := Vfy)
      (Pprep := Pprep) (bank := bank) (retained := retained) (split := split) (tracks := tracks)
      lam C tape past F.targetAcceptedLayout columns fault F.slots := by
  intro x μ v d cut begin count boundary plans prepared sourceRounds bits base keys π tapes hSuffix hGraph
    hPass hPrefix hDisclosed hExtend hBegin hAdmit hDone hNext F columns fault hClean
  obtain ⟨R,hJobs,hHorizon,hOrders,hPerm,hRoster,hReplay⟩ :=
    protocolOriginalCCZController_fromGraphFour hFront hAuth hLayout hCCZ hCap hFrontCap
      lam C tape reference graph disclosed past hSuffix hGraph hPass hPrefix hDisclosed hExtend hBegin hAdmit hDone hNext F
  let B := F.targetAcceptedLayout
  have hDepth : 0 < D lam C := by
    have hμ : 0 < μ := by dsimp only [μ]; unfold protocolScale; omega
    have hPow : 0 < μ^3 := pow_pos hμ _
    change 0 < Nat.clog 2 (μ^3+2*(8*μ)+1)
    apply Nat.clog_pos (by decide)
    omega
  let marked (j : Roots R) := fault (R.originalCCZForestStartJobIndex hJobs j)
  have hOrders' : R.orders = FourRosterReplay.secrets B.tapes := by
    have hTape := (protocolPreparationTapes_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).2
    change R.orders = tapes.map (fun w : Str => w.getD 0 false)
    let firstBit (ws : List Str) : List Bool := ws.map (fun w : Str => w.getD 0 false)
    have hOld : R.orders = firstBit (protocolPreparationRunTapes lam C boundary tape) := hOrders
    exact hOld.trans (congrArg firstBit hTape)
  have hState : R.stateAt split tracks begin (Vfy.msgBound x) past = some (NativeCCZKeyState.initial (Pprep lam C).n R.nodes) := by
    unfold NativeCCZRun.stateAt
    rw [hBegin,Nat.sub_self,Nat.zero_min]
    rfl
  obtain ⟨initial,_,hZero⟩ := targetSeedFromAcceptedRoster_forTapes hSeed v d B.bits B.base (Pprep lam C).n B.sourceRounds
    lam C Vfy (prior.rounds x) B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  let rosterPlans := preparationRosterPlans v d B.bits B.perm (Jobs lam C) B.tapes
  have hInitial (q : Fin (ambientWidth C.n (targetTicketBits lam C))) :
      ∃ L : PreparationLeafPlacement .zero v B.base (Pprep lam C).n B.sourceRounds rosterPlans,
        B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
        initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
          (L.distillationBank B.keys) 0 d ⟨0,by decide⟩ := by
    obtain ⟨L,_,hBank,_,hPad⟩ := hZero q
    exact ⟨L,hBank,hPad⟩
  obtain ⟨leaf,hClear,hWeight,hDensity⟩ :=
    R.originalCCZForestStartGraph_density B hJobs F.slots hPerm hRoster hDepth initial columns marked
      (fun q => hInitial q) (fun j l => hClean (R.originalCCZForestStartJobIndex hJobs j) l)
  exact ⟨R,hJobs,hRoster,hDepth,hHorizon,hOrders',hPerm,hState,hReplay,hWeight,leaf,hClear,hDensity⟩

end

end QSampVerif.HNTest.NativeMeasurement
