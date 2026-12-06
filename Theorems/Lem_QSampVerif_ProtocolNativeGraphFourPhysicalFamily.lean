import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetData
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestAllStartPads
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev CCZ (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2

private theorem protocolDistillationOrderTable_sameSuffix (lam : ℕ) (C : TargetCircuit) (first : ℕ)
    (left right : Str) (h : left.drop first = right.drop first) :
    protocolDistillationOrderTable lam C first left = protocolDistillationOrderTable lam C first right :=
  congrArg FourRosterReplay.secrets
    (protocolPreparationTapes_eq_of_drop lam C first first left right (Nat.le_refl _) h).2

private abbrev InitialBoundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (lam : ℕ) (C : TargetCircuit) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks

private abbrev GraphStartKey (lam : ℕ) (C : TargetCircuit) := CCZ lam C × TargetOriginalFourRootPads (V lam C) lam C

/-- Authenticate the original uniform physical start family using the exact
per-word raw prefix and the original live target callbacks. -/
theorem originalGraphFourPhysicalFamily_of_actual
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {offset bank retained : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} (reference : Str)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C)
    (A : InitialBoundary Vfy beforeCCZ Pprep split tracks lam C)
    (origin : GraphStartKey lam C → Str) (history : GraphStartKey lam C → Transcript) :
    let x := commonInput lam C
    let first := (offset x).length
    let last := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let targetOrder (i : TargetCCZIndex lam C) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C first reference)
    (∀ p : GraphStartKey lam C, ∃ W : InitialBoundary Vfy beforeCCZ Pprep split tracks lam C,
      W.seed = NativeCCZKeyState.initial (Pprep lam C).n W.run.nodes ∧
      W.run.originalCCZForestStartPads W.layout W.jobs hSlots =
        targetOriginalForestPhysicalPadEquiv W.run (targetOriginalForestPadBanks W.run W.jobs p) ∧
      W.tape = origin p ∧ W.prior = history p ∧ W.tape.drop first = reference.drop first ∧
      A.run.SuffixGeometryEq W.run ∧ W.layout.place = A.layout.place ∧
      last+W.run.horizon = prior.rounds x ∧ ProtocolOriginalForestTargetView prior bank retained W ∧
      W.layout.originalTargetCCZOrder = targetOrder) →
    ∃ L : OriginalCCZPhysicalBoundaryFamily A.run A.member 0 Vfy x last g r split tracks lam C,
      (∀ p, A.run.SuffixGeometryEq (L.witness p).run) ∧
      ∀ p,
        let key := originalGraphFourStartPadWord A.run A.jobs A.member p
        let W := L.witness p
        W.tape = origin key ∧ W.prior = history key ∧ W.tape.drop first = reference.drop first ∧
        ProtocolOriginalForestTargetData prior bank retained offset A.layout.place targetOrder hSlots W (L.fresh p) := by
  intro x first last g r targetOrder h
  let keep (c : CCZ lam C) (root : TargetOriginalFourRootPads (V lam C) lam C)
      (W : InitialBoundary Vfy beforeCCZ Pprep split tracks lam C) : Prop :=
    W.tape = origin (c,root) ∧ W.prior = history (c,root) ∧ W.tape.drop first = reference.drop first ∧
    A.run.SuffixGeometryEq W.run ∧ W.layout.place = A.layout.place ∧
    last+W.run.horizon = prior.rounds x ∧ ProtocolOriginalForestTargetView prior bank retained W ∧
    W.layout.originalTargetCCZOrder = targetOrder
  obtain ⟨L,hKeep,hFresh⟩ := originalCCZPhysicalBoundaryFamily_zero_of_startPads_with A.run A.jobs A.member hSlots
    keep (fun c root => h (c,root))
  refine ⟨L,?_,?_⟩
  · intro p
    exact (hKeep p).2.2.2.1
  · intro p
    have hk := hKeep p
    have hOrders := protocolDistillationOrderTable_sameSuffix lam C first (L.witness p).tape reference hk.2.2.1
    refine ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.2.2.2.1,hk.2.2.2.2.2.1,hk.2.2.2.2.1,?_,hFresh p,hk.2.2.2.2.2.2.2⟩
    intro i
    exact congrArg (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)) hOrders

end

end QSampVerif.HNTest.NativeMeasurement
