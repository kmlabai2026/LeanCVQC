import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetObserver
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestObserver
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestStartFresh

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Place (Pprep : ℕ → TargetCircuit → Prover) (lam : ℕ) (C : TargetCircuit) :=
  PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n
private abbrev Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (past : ℕ) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C → Pad (Positions (V lam C))

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam past : ℕ} {C : TargetCircuit}

/-- Each actual original boundary retains the same target geometry and
order word, together with its own authentic original fresh pad table. -/
structure ProtocolOriginalForestTargetData
    (prior : ClassicalVerifier) (bank retained offset : Str → Str)
    (place : Place Pprep lam C) (orders : TargetCCZIndex lam C → Fin 3 → Bool)
    (slots : Slots lam C) (A : Boundary Vfy beforeCCZ Pprep split tracks lam C past) (fresh : Fresh lam C) : Prop where
  view : ProtocolOriginalForestTargetView prior bank retained A
  clock : beforeCCZ.rounds (commonInput lam C)+A.run.horizon = prior.rounds (commonInput lam C)
  place_eq : A.layout.place = place
  orders_eq : ∀ i : TargetCCZIndex lam C,
    targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
      (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length A.tape) = orders i
  fresh_eq : fresh = targetOriginalFreshPacketPadEquiv (V lam C) lam C
    (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C
      (A.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots).originalRosterKeyTape.1).1
  layout_orders : A.layout.originalTargetCCZOrder = orders

variable {place : Place Pprep lam C} {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}

/-- Original target data persists when the original node replay
advances along its literal raw history. -/
theorem ProtocolOriginalForestTargetData.extend
    {later : ℕ} {A : Boundary Vfy beforeCCZ Pprep split tracks lam C past}
    {B : Boundary Vfy beforeCCZ Pprep split tracks lam C later} {a b : Fresh lam C}
    (h : ProtocolOriginalForestTargetData prior bank retained offset place orders slots A a)
    (hRun : B.run = A.run) (hLayout : B.layout = A.layout)
    (hTape : B.tape = A.tape) (hPrefix : A.prior <+: B.prior) (hFresh : b = a) :
    ProtocolOriginalForestTargetData prior bank retained offset place orders slots B b := by
  refine ⟨h.view.extend hRun hLayout hTape hPrefix,?_,hLayout ▸ h.place_eq,?_,?_,?_⟩
  · rw [hRun]
    exact h.clock
  · intro i
    rw [hTape]
    exact h.orders_eq i
  · rw [hFresh,hLayout]
    exact h.fresh_eq
  · rw [hLayout]
    exact h.layout_orders

/-- The actual terminal `hEnd` relation of the original physical
suffix consumes the original target data and each live pad witness. -/
theorem ProtocolOriginalForestTargetData.acceptedReader_eq
    {A B : Boundary Vfy beforeCCZ Pprep split tracks lam C past} {freshA freshB : Fresh lam C}
    (hA : ProtocolOriginalForestTargetData prior bank retained offset place orders slots A freshA)
    (hB : ProtocolOriginalForestTargetData prior bank retained offset place orders slots B freshB)
    (P : Prover) (hOut : C.outW.Nodup) (hContext : TargetFrontContextSpec prior.rounds bank context)
    (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (hDepth : 0 < D lam C) (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (member : Roots R → CCZPublicMembers (D lam C))
    (hGeometry : A.run.SuffixGeometryOn B.run (past*Rounds))
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions (V lam C)))
    (hpA : OriginalCCZBoundaryOnPad R member A p freshA) (hpB : OriginalCCZBoundaryOnPad R member B p freshB) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let clock := st+past*Rounds
    ∀ count : ℕ, clock+count = prior.rounds x → ∀ a : Path P clock count,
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
  intro x st clock count hClock
  have hLen : st+(past*Rounds+count) = st+A.run.horizon :=
    (Nat.add_assoc _ _ _).symm.trans (hClock.trans hA.clock.symm)
  exact protocolOriginalForestTargetOutput_agree P hOut hContext hSeed hRuntime slots hDepth hOffset R member A B
    hA.view hB.view hGeometry (hA.place_eq.trans hB.place_eq.symm)
    (fun i => (hA.orders_eq i).trans (hB.orders_eq i).symm) p freshA freshB hpA hpB hA.fresh_eq hB.fresh_eq
    count hClock (Nat.add_left_cancel hLen).le

/-- The actual retained target data propagates through a genuine
original node replay for every surviving independent physical pad. -/
theorem ProtocolOriginalForestTargetData.replaysNode
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (member : Roots R → CCZPublicMembers (D lam C))
    (j : Roots R) (node : CCZTreeNode (D lam C)) (P : Prover) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    ∀ (L : OriginalCCZPhysicalBoundaryFamily R member k Vfy x st gates reports split tracks lam C)
      (M : OriginalCCZPhysicalBoundaryFamily R member (k+1) Vfy x st gates reports split tracks lam C)
      (raw : Path P (st+k*Rounds) Rounds),
      OriginalCCZPhysicalBoundaryFamily.ReplaysNode R member j node L M raw →
      (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) →
      ∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (M.witness p) (M.fresh p) := by
  intro x st gates reports k L M raw hReplay hL p
  obtain ⟨old,hRun,hLayout,hTape,hPrior,hFresh⟩ := hReplay p
  let W := OriginalCCZPhysicalBoundaryFamily.onNode R member j node L old raw
  have hPrefix : (L.witness old).prior <+: (M.witness p).prior := by
    have hRaw : W.prior <+: W.nextTranscript := W.nextTranscript_prefix ▸ List.take_prefix _ _
    exact hPrior.symm ▸ hRaw
  exact (hL old).extend hRun hLayout hTape hPrefix hFresh

end

end QSampVerif.HNTest.NativeMeasurement
