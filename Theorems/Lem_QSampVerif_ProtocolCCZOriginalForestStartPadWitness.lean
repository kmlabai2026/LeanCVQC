import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadView
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartPadRecorded

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10700
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

private theorem physicalPad_initial_packet
    {v d ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (w : OriginalCCZBoundaryRealization v d ambient lam C Vfy x start gates reports 0 split tracks)
    (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v))
    (hSeed : w.seed = NativeCCZKeyState.initial ambient w.run.nodes)
    (j : Fin (cczRootJobIndices w.run.jobs).length) (p : CCZTreePacket d) :
    w.physicalPad fresh (.inl (j,p)) =
      (w.run.originalCCZReplayBlock w.layout w.jobs j).originalPacketPad p w.layout.keyDigits := by
  let P := w.run.originalCCZReplayBlock w.layout w.jobs j
  let f (s : NativeCCZKeyState v) := P.liveTreePad w.layout.keyDigits s p
  change f w.seed = P.originalPacketPad p w.layout.keyDigits
  exact (congrArg f hSeed).trans (P.originalTree_initialLivePad w.layout.keyDigits w.run.nodes p)

/-- The effective key state of an admitted zero-boundary realization
reads the same original physical pad table as the entering forest ket. -/
theorem physicalPad_start
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (w : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks)
    (hSeed : w.seed = NativeCCZKeyState.initial ambient w.run.nodes)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports) :
    let F := w.layout.fourReplay gates reports hSlots
    let fresh := targetOriginalFreshPacketPadEquiv (V lam C) lam C
      (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1
    w.physicalPad fresh = w.run.originalCCZForestStartPads w.layout w.jobs hSlots := by
  intro F fresh
  let bank : TargetOriginalFourPadBanks (V lam C) lam C :=
    (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1
  let K := targetOriginalForestPhysicalPadEquiv w.run
    (w.run.originalCCZForestLeaf w.layout w.jobs,bank,w.run.originalCCZForestAux w.layout w.jobs)
  change w.physicalPad fresh = K
  have hSplit := targetOriginalForestPhysicalPadEquiv_apply (lam := lam) (C := C) w.run
    (w.run.originalCCZForestLeaf w.layout w.jobs) bank (w.run.originalCCZForestAux w.layout w.jobs)
  funext a
  rcases a with ⟨j,⟨l,r⟩|⟨n,b⟩⟩|t
  · let P := w.run.originalCCZReplayBlock w.layout w.jobs j
    have hw : w.physicalPad fresh (.inl (j,.inl (l,r))) = P.originalPacketPad (.inl (l,r)) w.layout.keyDigits :=
      physicalPad_initial_packet w fresh hSeed j (.inl (l,r))
    have hk : K (.inl (j,.inl (l,r))) = P.originalPacketPad (.inl (l,r)) w.layout.keyDigits :=
      hSplit.1 j l r
    exact hw.trans hk.symm
  · let P := w.run.originalCCZReplayBlock w.layout w.jobs j
    have hw : w.physicalPad fresh (.inl (j,.inr (n,b))) = P.originalPacketPad (.inr (n,b)) w.layout.keyDigits :=
      physicalPad_initial_packet w fresh hSeed j (.inr (n,b))
    have hk : K (.inl (j,.inr (n,b))) = P.originalPacketPad (.inr (n,b)) w.layout.keyDigits :=
      hSplit.2.1 j n b
    exact hw.trans hk.symm
  · change fresh t = K (.inr t)
    exact (hSplit.2.2 t).symm

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization
