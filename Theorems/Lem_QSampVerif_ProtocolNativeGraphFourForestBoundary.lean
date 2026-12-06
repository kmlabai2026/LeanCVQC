import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourForestEntry
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureStart
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryRealization

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13600
set_option synthInstance.maxSize 512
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

/-- The same admitted post-Four physical row becomes the original
boundary-realization object used by every later chronological CCZ node.
Its earlier retired packet bank is empty and the original live graph
Born weight remains a single outer scalar. -/
theorem ProtocolNativeGraphFourForestEntry.toBoundary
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
      lam C tape past B columns fault hSlots) :
    let x := commonInput lam C
    let ambient := (Pprep lam C).n
    let start := beforeCCZ.rounds x
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let F := B.fourReplay gates reports hSlots
    let padded := originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns
    ∃ (W : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks)
      (hDepth : 0 < D lam C)
      (clear : Roots W.run → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ),
      let Q := W.run
      let C₀ := W.layout
      let G₀ := W.jobs
      let s := W.seed
      let pad := Q.originalCCZForestStartPads C₀ G₀ hSlots
      let place := Q.targetOriginalCCZForestPlace C₀ G₀ W.roster hDepth s
      let carrier := Q.originalCCZForestPlaceOn place (Q.originalCCZForestSlots lam C 0 W.member)
      let blank : QState ambient := fun x => if (ambientPacketBasis carrier x).2 = (fun _ => false) then 1 else 0
      let fresh := targetOriginalFreshPacketPlacement C₀ Q G₀ W.roster hDepth s
      let marked (j : Roots Q) := fault (Q.originalCCZForestStartJobIndex G₀ j)
      let wt := Q.originalCCZForestStartGraphWeight G₀ columns
      C₀ = B ∧ W.tape = tape ∧ W.prior = past ∧
      Q.horizon = protocolCCZDistillationRounds lam C ∧ Q.orders = FourRosterReplay.secrets B.tapes ∧
      B.perm = flatTrapPermutation Q.π ∧ s = NativeCCZKeyState.initial ambient Q.nodes ∧
      W.keys = (fun j => Sum.elim (Q.originalCCZForestLeaf C₀ G₀ j) (fun _ => fun _ => ⟨0,0⟩)) ∧
      Q.OriginalCCZForestClearInvariant marked 0 clear ∧
      0 ≤ wt ∧
      (∀ t : Transcript, past <+: t →
        let view := Vfy.view x tape t
        let current := Q.stateAt split tracks start (Vfy.msgBound x) t
        bank view = tup [wireList (List.ofFn (flatTrapPermutation Q.π)),tup Q.roster] ∧
        retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape t) = current.map (fun _ => [])) ∧
      ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits ambient) ℂ),
        amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher padded) =
          wt • amplitudeDensity (G *ᵥ Q.originalCCZForestPureKet C₀ G₀ 0 W.member gates reports hSlots clear pad
            C₀.originalTargetCCZOrder fresh (fun _ _ => 1) blank) := by
  intro x ambient start gates reports F padded
  obtain ⟨Q,hJobs,hRoster,hDepth,hHorizon,hOrders,hPerm,hState,hReplay,hWeight,leaf,hClear,hDensity⟩ := hEntry
  let member : Roots Q → CCZPublicMembers (D lam C) := fun _ _ _ _ => false
  let keys (j : Roots Q) : MagicSource (D lam C) → RegisterKeys (V lam C) 3 :=
    Sum.elim (Q.originalCCZForestLeaf B hJobs j) (fun _ => fun _ => ⟨0,0⟩)
  let seed : NativeCCZKeyState (V lam C) := NativeCCZKeyState.initial ambient Q.nodes
  let W : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks :=
    ⟨Q,B,hJobs,hRoster,member,keys,seed,tape,past,by simpa only [Nat.zero_mul,Nat.add_zero] using hClock,hState,
      (hDensity member).1,fun t ht h => (hReplay t ht).2.2.2 h⟩
  let idle (_ : Roots Q) (_ : CCZTreeNode (D lam C)) : RegisterBasis (V lam C) 3 → ℂ :=
    authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)
  let clear (j : Roots Q) := Sum.elim (leaf j) (idle j)
  refine ⟨W,hDepth,clear,rfl,rfl,rfl,hHorizon,hOrders,hPerm,rfl,rfl,hClear,hWeight,?_,?_⟩
  · intro t ht
    exact ⟨(hReplay t ht).1,(hReplay t ht).2.1,(hReplay t ht).2.2.1⟩
  · intro n G
    have hKet := Q.originalCCZForestStartKet_eq_pure B hJobs hRoster hSlots hDepth seed hPerm member leaf idle
    exact ((hDensity member).2 n G).trans (congrArg (fun ψ : QState ambient =>
      (Q.originalCCZForestStartGraphWeight hJobs columns) • amplitudeDensity (G *ᵥ ψ)) hKet)

end

end QSampVerif.HNTest.NativeMeasurement
