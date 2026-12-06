import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourForestBoundary
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartPadRecorded

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 12400
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) := Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev CCZ (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2

/-- The actual admitted post-Four row enters the original forest with
the exact physical combination of its retained graph CCZ and Four
root pad words. The same statement holds at every original ranked tape. -/
theorem ProtocolNativeGraphFourForestEntry.toPadBoundary
    {beforeCCZ prior Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    (B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C)
    (columns : Cols lam C) (fault : Fault lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C)
    (hClock : past.length = beforeCCZ.rounds (commonInput lam C))
    (hEntry : ProtocolNativeGraphFourForestEntry (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := Vfy)
      (Pprep := Pprep) (bank := bank) (retained := retained) (split := split) (tracks := tracks)
      lam C tape past B columns fault hSlots)
    (c : CCZ lam C) (root : TargetOriginalFourRootPads (V lam C) lam C) :
    let x := commonInput lam C
    let ambient := (Pprep lam C).n
    let start := beforeCCZ.rounds x
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let F := B.fourReplay gates reports hSlots
    let E := originalRosterSelectedGraphPadSplit (V lam C) (D lam C) (Jobs lam C)
    (E F.originalRosterSelectedGraphPadTable).2 = c →
    F.originalRosterKeyTape.1 = root →
    ∃ (W : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks)
      (hDepth : 0 < D lam C)
      (clear : Roots W.run → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ),
      let R := W.run
      let B' := W.layout
      let pad := targetOriginalForestPhysicalPadEquiv R (targetOriginalForestPadBanks R W.jobs (c,root))
      let place := R.targetOriginalCCZForestPlace B' W.jobs W.roster hDepth W.seed
      let carrier := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C 0 W.member)
      let blank : QState ambient := fun x => if (ambientPacketBasis carrier x).2 = (fun _ => false) then 1 else 0
      let fresh := targetOriginalFreshPacketPlacement B' R W.jobs W.roster hDepth W.seed
      let marked (j : Roots R) := fault (R.originalCCZForestStartJobIndex W.jobs j)
      let wt := R.originalCCZForestStartGraphWeight W.jobs columns
      B' = B ∧ W.tape = tape ∧ W.prior = past ∧
      R.horizon = protocolCCZDistillationRounds lam C ∧ R.orders = FourRosterReplay.secrets B.tapes ∧
      B.perm = flatTrapPermutation R.π ∧ W.seed = NativeCCZKeyState.initial ambient R.nodes ∧
      R.OriginalCCZForestClearInvariant marked 0 clear ∧ 0 ≤ wt ∧
      R.originalCCZForestStartPads B' W.jobs hSlots = pad ∧
      (∀ t : Transcript, past <+: t →
        let view := Vfy.view x tape t
        let current := R.stateAt split tracks start (Vfy.msgBound x) t
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape t) = current.map (fun _ => [])) ∧
      ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits ambient) ℂ),
        amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher
          (originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns)) =
          wt • amplitudeDensity (G *ᵥ R.originalCCZForestPureKet B' W.jobs 0 W.member gates reports hSlots clear pad
            B'.originalTargetCCZOrder fresh (fun _ _ => 1) blank) := by
  intro x ambient start gates reports F E hCCZ hRoot
  obtain ⟨W,hDepth,clear,hLayout,hTape,hPast,hHorizon,hOrders,hPerm,hSeed,_,hClear,hWeight,hRead,hDensity⟩ :=
    hEntry.toBoundary lam C tape past B columns fault hSlots hClock
  let R := W.run
  let p := ((E F.originalRosterSelectedGraphPadTable).2,F.originalRosterKeyTape.1)
  let xPad := targetOriginalForestPhysicalPadEquiv R (targetOriginalForestPadBanks R W.jobs (c,root))
  have hPad' : R.originalCCZForestStartPads W.layout W.jobs hSlots =
      targetOriginalForestPhysicalPadEquiv R (targetOriginalForestPadBanks R W.jobs p) := by
    have hStart := congrArg
      (fun L : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C => R.originalCCZForestStartPads L W.jobs hSlots)
      hLayout
    exact hStart.trans (R.originalCCZForestStartPads_recorded B W.jobs hSlots)
  have hPad : R.originalCCZForestStartPads W.layout W.jobs hSlots = xPad :=
    hPad'.trans (congrArg (fun a => targetOriginalForestPhysicalPadEquiv R (targetOriginalForestPadBanks R W.jobs a))
      (Prod.ext hCCZ hRoot))
  refine ⟨W,hDepth,clear,hLayout,hTape,hPast,hHorizon,hOrders,hPerm,hSeed,hClear,hWeight,hPad,hRead,?_⟩
  intro n G
  let place := R.targetOriginalCCZForestPlace W.layout W.jobs W.roster hDepth W.seed
  let carrier := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C 0 W.member)
  let blank : QState ambient := fun x => if (ambientPacketBasis carrier x).2 = (fun _ => false) then 1 else 0
  let fresh := targetOriginalFreshPacketPlacement W.layout R W.jobs W.roster hDepth W.seed
  let wt := R.originalCCZForestStartGraphWeight W.jobs columns
  let output (p : R.OriginalCCZForestSlot lam C → Pad (Positions (V lam C))) :=
    wt • amplitudeDensity (G *ᵥ R.originalCCZForestPureKet W.layout W.jobs 0 W.member gates reports hSlots clear p
      W.layout.originalTargetCCZOrder fresh (fun _ _ => 1) blank)
  exact (hDensity n G).trans (congrArg output hPad)

end

end QSampVerif.HNTest.NativeMeasurement
