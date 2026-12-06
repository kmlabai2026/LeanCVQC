import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetData

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 13600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C → Pad (Positions (V lam C))

/-- The retained original observer supplied by a genuine native CCZ
node reads the full physical target suffix with its strict original
guards. The existential successor keeps the same authentic data. -/
theorem protocolNativeOriginalForest_selectedTargetObserver
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank context seed retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} (P : Prover) (hOut : C.outW.Nodup)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (hDepth : 0 < D lam C) (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (member : Roots R → CCZPublicMembers (D lam C))
    (j : Roots R) (node : CCZTreeNode (D lam C))
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let v := V lam C
    let d := D lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := st+(k+1)*Rounds
    let count := prior.rounds x-clock
    let remain := (targetReadRounds lam C).length
    let S := R.originalCCZForestSlots lam C k member
    let T := R.originalCCZForestSlots lam C (k+1) member
    let AType := OriginalCCZBoundaryRealization v d (Pprep lam C).n lam C Vfy x st g r (k+1) split tracks
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D₁ := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let output (A : AType) := protocolOriginalForestTargetOutput A
    ∀ (L : OriginalCCZPhysicalBoundaryFamily R member k Vfy x st g r split tracks lam C)
      (raw : Path P (st+k*Rounds) Rounds)
      (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n) (pick : Labels → Prop),
      let W (p : S → Pad (Positions v)) := onNode R member j node L p raw
      let Admit (p : S → Pad (Positions v)) (s : NativeCCZKeyState v) :=
        (W p).run.stateAt split tracks st (Vfy.msgBound x) (W p).nextTranscript = some s ∧
          cczStateMembers ((W p).root.val*cczDistillationNodes d) s.verifierState (W p).node = (W p).member (W p).root (W p).node
      (∀ n, (cczUseReadWord n).length*(3*7^v) ≤ r) → 36*(3*7^v) ≤ r → 2*(3*7^v) ≤ r →
      (∀ p, (W p).run.π = π) → (∀ p, (W p).publicFields = F) → (∀ p b, (W p).selected b ↔ pick b) →
      (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) →
      (∀ p q, (W p).run.SuffixGeometryOn (W q).run ((k+1)*Rounds)) →
      ∃ read : (T → Pad (Positions v)) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O lam C → ℂ),
        (∀ p s, Admit p s →
          let w := W p
          let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member j)
          ∃ A : AType, A.run = w.run ∧ A.layout = w.layout ∧ A.tape = w.tape ∧
            A.prior = w.nextTranscript ∧ A.seed = s ∧
            read (D₁.symm (live,(E p).2)) = nativeAcceptedOutputLinear P A.next (output A) clock (count+remain) A.prior) ∧
        ((∃ p s, Admit p s) →
          ∃ M : OriginalCCZPhysicalBoundaryFamily R member (k+1) Vfy x st g r split tracks lam C,
            ReplaysNode R member j node L M raw ∧
            (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (M.witness p) (M.fresh p)) ∧
            ∀ p, let A := M.witness p
              read p = nativeAcceptedOutputLinear P A.next (output A) clock (count+remain) A.prior) := by
  intro x st g r v d k clock count remain S T AType E D₁ output L raw π F pick W Admit hUse hSyn hBell
    hCode hFields hPick hData hGeometry
  let OnPath (A : AType) (fresh : Fresh lam C) :=
    ∃ p : S → Pad (Positions v), A.run = (W p).run ∧ A.layout = (W p).layout ∧ A.tape = (W p).tape ∧
      A.prior = (W p).nextTranscript ∧ fresh = L.fresh p
  have pathData (A : AType) (fresh : Fresh lam C) (h : OnPath A fresh) :
      ProtocolOriginalForestTargetData prior bank retained offset place orders slots A fresh := by
    obtain ⟨p,hRun,hLayout,hTape,hPrior',hFresh⟩ := h
    have hPref : (L.witness p).prior <+: A.prior := by
      have hp : (W p).prior <+: (W p).nextTranscript := (W p).nextTranscript_prefix ▸ List.take_prefix _ _
      exact hPrior'.symm ▸ hp
    exact (hData p).extend hRun hLayout hTape hPref hFresh
  have finish (A : AType) (fresh : Fresh lam C) (h : OnPath A fresh) : clock+count = prior.rounds x := by
    have hRoom := (pathData A fresh h).clock
    have hStart : clock ≤ st+A.run.horizon := by
      refine Nat.add_le_add_left ?_ st
      have hRank : k+1 ≤ R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
      have hJobs : A.run.jobs = R.jobs := A.jobs.trans L.originalJobs.symm
      have hNodes : A.run.nodes = R.nodes :=
        congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes d) hJobs
      change (k+1)*Rounds ≤ A.run.nodes*Rounds
      rw [hNodes]
      exact Nat.mul_le_mul_right _ hRank
    have hAfter : clock ≤ prior.rounds x := hStart.trans hRoom.le
    exact Nat.add_sub_of_le hAfter
  have hLen (A : AType) (fresh : Fresh lam C) (ha : OnPath A fresh) : (k+1)*Rounds+count ≤ A.run.horizon := by
    apply Nat.le_of_eq
    apply Nat.add_left_cancel (n := st)
    exact (Nat.add_assoc _ _ _).symm.trans ((finish A fresh ha).trans (pathData A fresh ha).clock.symm)
  have hGeom (A B : AType) (f g : Fresh lam C) (ha : OnPath A f) (hb : OnPath B g) :
      A.run.SuffixGeometryOn B.run ((k+1)*Rounds) := by
    obtain ⟨p,hRunA,_,_,_,_⟩ := ha
    obtain ⟨q,hRunB,_,_,_,_⟩ := hb
    rw [hRunA,hRunB]
    exact hGeometry p q
  have hReject (A : AType) (fresh : Fresh lam C) (ha : OnPath A fresh) :=
    protocolOriginalForestTargetOutput_reject P A (pathData A fresh ha).view (hPrior A.tape) count (finish A fresh ha)
  have hEnd (A B : AType) (p : T → Pad (Positions v)) (f g : Fresh lam C)
      (ha : OnPath A f) (hb : OnPath B g)
      (hp : OriginalCCZBoundaryOnPad R member A p f) (hq : OriginalCCZBoundaryOnPad R member B p g) :=
    (pathData A f ha).acceptedReader_eq (pathData B g hb) P hOut hContext hSeed hRuntime hDepth hOffset R member
      (hGeom A B f g ha hb) p hp hq count (finish A f ha)
  obtain ⟨read,hRead,hSucc⟩ := selectedObserver_exists R member j node L raw π F pick hUse hSyn hBell hCode hFields hPick
    count remain output hLen hGeom hReject hEnd
  refine ⟨read,?_,?_⟩
  · intro p s hs
    obtain ⟨A,_,hR⟩ := hRead p s hs
    exact ⟨A,hR⟩
  · intro h
    obtain ⟨M,hReplay,hr⟩ := hSucc h
    exact ⟨M,hReplay,ProtocolOriginalForestTargetData.replaysNode R member j node P L M raw hReplay hData,hr⟩

end

end QSampVerif.HNTest.NativeMeasurement
