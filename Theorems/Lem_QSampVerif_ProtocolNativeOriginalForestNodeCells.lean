import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestNodeRead
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSharedGeometry

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Label := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (member : Roots R → CCZPublicMembers (D lam C))
variable (j : Roots R) (node : CCZTreeNode (D lam C))

private abbrev x := commonInput lam C
private abbrev start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev clock := start beforeCCZ lam C+rank R j node*Rounds
private abbrev nextClock := start beforeCCZ lam C+(rank R j node+1)*Rounds
private abbrev tail := prior.rounds (commonInput lam C)-nextClock (beforeCCZ := beforeCCZ) R j node+(targetReadRounds lam C).length
private abbrev Gates := protocolFourGateSlots lam C
private abbrev Reports := protocolFourReportSlots lam C
private abbrev Pads (m : Roots R → CCZPublicMembers (D lam C)) (i : ℕ) :=
  R.originalCCZForestSlots lam C i m → Pad (Positions (V lam C))
private abbrev BFamily (m : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (start beforeCCZ lam C) (Gates (lam := lam) (C := C))
    (Reports (lam := lam) (C := C)) split tracks lam C
private abbrev Boundary (k : ℕ) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (start beforeCCZ lam C) (Gates (lam := lam) (C := C)) (Reports (lam := lam) (C := C)) k split tracks

variable (L : BFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R member (rank R j node))
variable (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)

private abbrev W (a : Path P (clock (beforeCCZ := beforeCCZ) R j node) Rounds) (m : Pick)
    (p : Pads R (currentMember R member j node m) (rank R j node)) :=
  onNode R (currentMember R member j node m) j node (selectedFamily R member j node L m) p a

private abbrev Admit (a : Path P (clock (beforeCCZ := beforeCCZ) R j node) Rounds) (m : Pick)
    (p : Pads R (currentMember R member j node m) (rank R j node)) (s : NativeCCZKeyState (V lam C)) : Prop :=
  let w := W R member j node L a m p
  w.run.stateAt split tracks (start beforeCCZ lam C) (Vfy.msgBound (commonInput lam C)) w.nextTranscript = some s ∧
    cczStateMembers (w.root.val*cczDistillationNodes (D lam C)) s.verifierState w.node = w.member w.root w.node

/-- The actual positive reader at one original raw and disclosed
member. Every admitted pad sample has the same next reader after
transport to the actual live original key. -/
structure OriginalForestPositiveNodeCell
    (a : Path P (clock (beforeCCZ := beforeCCZ) R j node) Rounds) (m : Pick) where
  read : Pads R (currentMember R member j node m) (rank R j node+1) →
    Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O lam C → ℂ)
  reads : ∀ p s, Admit R member j node L a m p s →
    let w := W R member j node L a m p
    let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (currentMember R member j node m j)
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) (currentMember R member j node m) j node tracks
    let F := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (currentMember R member j node m) j node
    ∃ A : Boundary (Vfy := Vfy) (beforeCCZ := beforeCCZ) (Pprep := Pprep) (split := split) (tracks := tracks)
        (lam := lam) (C := C) (rank R j node+1),
      A.tape = w.tape ∧ A.prior = w.nextTranscript ∧
      read (F.symm (live,(E p).2)) = nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
        (nextClock (beforeCCZ := beforeCCZ) R j node) (tail (beforeCCZ := beforeCCZ) (prior := prior) R j node) A.prior
  successor : (∃ p s, Admit R member j node L a m p s) →
    ∃ M : BFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks)
        R (currentMember R member j node m) (rank R j node+1),
      ReplaysNode R (currentMember R member j node m) j node (selectedFamily R member j node L m) M a ∧
      (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (M.witness p) (M.fresh p)) ∧
      ∀ p, let A := M.witness p
        read p = nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
          (nextClock (beforeCCZ := beforeCCZ) R j node) (tail (beforeCCZ := beforeCCZ) (prior := prior) R j node) A.prior
  positive : ∀ p, NativeAcceptedOutputLinear.Positive (read p)

private theorem selectedFamily_fromPad (m : Pick) (q : Pads R (currentMember R member j node m) (rank R j node)) :
    let B := selectedFamily R member j node L m
    let p := (selectedPadEquiv R member j node lam C m).symm q
    B.witness q = L.witness p ∧ B.fresh q = L.fresh p := by
  intro B p
  let e := selectedPadEquiv R member j node lam C m
  have hw : B.witness (e p) = L.witness p := selectedFamily_witness R member j node L m p
  have hf : B.fresh (e p) = L.fresh p := by
    let t := Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C)
      (rank R j node) member (currentMember R member j node m) (currentMember_past R member j node m))
    change L.fresh (fun i => p (t.symm (t i))) = L.fresh p
    exact congrArg L.fresh (funext fun i => congrArg p (t.symm_apply_apply i))
  rw [e.apply_symm_apply q] at hw hf
  exact ⟨hw,hf⟩

/-- Choose the literal positive continuation on each physical member
and raw word using the common original placement and actual order table. -/
noncomputable def originalForestPositiveNodeCell
    (hOut : C.outW.Nodup) (hContext : TargetFrontContextSpec prior.rounds bank context)
    (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (hDepth : 0 < D lam C) (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (hUse : ∀ n, (cczUseReadWord n).length*(3*7^V lam C) ≤ Reports (lam := lam) (C := C))
    (hSyn : 36*(3*7^V lam C) ≤ Reports (lam := lam) (C := C))
    (hBell : 2*(3*7^V lam C) ≤ Reports (lam := lam) (C := C))
    (hData : ∀ p : Pads R member (rank R j node),
      ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p))
    (hGeometry : L.HasGeometry) (hOrders : ∀ p, (L.witness p).run.orders = R.orders)
    (a : Path P (clock (beforeCCZ := beforeCCZ) R j node) Rounds) (m : Pick) :
    OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      R member j node L place orders slots a m := by
  let chosen := currentMember R member j node m
  let B := selectedFamily R member j node L m
  let z : Pads R chosen (rank R j node) := fun _ => ⟨0,0⟩
  let w := W R member j node L a m
  let rawFields := (w z).publicFields
  let pick (b : Label) := (w z).selected b
  have hB (p : Pads R chosen (rank R j node)) := selectedFamily_fromPad R member j node L m p
  have hDataB (p : Pads R chosen (rank R j node)) :
      ProtocolOriginalForestTargetData prior bank retained offset place orders slots (B.witness p) (B.fresh p) := by
    rw [(hB p).1,(hB p).2]
    exact hData _
  have hGeomB : B.HasGeometry := fun p => by rw [(hB p).1]; exact hGeometry _
  have hOrderB (p : Pads R chosen (rank R j node)) : (w p).run.orders = R.orders := by
    change (B.witness p).run.orders = R.orders
    rw [(hB p).1]
    exact hOrders _
  have hCode (p : Pads R chosen (rank R j node)) : (w p).run.π = R.π := (hGeomB p).perm.symm
  have hFields (p : Pads R chosen (rank R j node)) : (w p).publicFields = rawFields :=
    onNode_fields_of_geometry (j := j) (node := node) B a hGeomB p z
  have hPick (p : Pads R chosen (rank R j node)) (b : Label) : (w p).selected b ↔ pick b := by
    let root := fun p => R.originalCCZRootIndexEquiv (w p).run (B.originalJobs.trans (w p).jobs.symm) j
    have hLength (p : Pads R chosen (rank R j node)) : (R.rootAt j).before.length = ((w p).run.rootAt (root p)).before.length :=
      (hGeomB p).otherRoot_beforeLength j
    have hOrder (p : Pads R chosen (rank R j node)) : (w p).order = (w z).order := by
      funext i g
      change (w p).run.orders.getD (cczUseControlJob (firstNodeJob ((w p).run.rootAt (root p)).before node) i g) false =
        (w z).run.orders.getD (cczUseControlJob (firstNodeJob ((w z).run.rootAt (root z)).before node) i g) false
      rw [hOrderB p,hOrderB z,firstNodeJob,firstNodeJob,←hLength p,←hLength z]
    have hp : (w p).member (w p).root = chosen j := witnessMember_root R chosen j node B p
    have hz : (w z).member (w z).root = chosen j := witnessMember_root R chosen j node B z
    change (∀ i, (w p).member (w p).root node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) ((w p).order i)) ↔
      (∀ i, (w z).member (w z).root node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) ((w z).order i))
    rw [hOrder p,hp,hz]
  have hFuture (p q : Pads R chosen (rank R j node)) :
      (w p).run.SuffixGeometryOn (w q).run ((rank R j node+1)*Rounds) :=
    ((hGeomB p).pair (hGeomB q)).mono (Nat.mul_le_mul_right _ (Nat.le_succ _))
  let h := protocolNativeOriginalForest_selectedTargetObserver_positive P hOut hContext hSeed hRuntime
    hDepth hOffset hPrior R chosen j node place orders slots B a R.π rawFields pick hUse hSyn hBell
    hCode hFields hPick hDataB hFuture
  exact ⟨h.choose,fun p s hs => by
    obtain ⟨A,_,_,ht,hp,_,hr⟩ := h.choose_spec.1 p s hs
    exact ⟨A,ht,hp,hr⟩,h.choose_spec.2.1,h.choose_spec.2.2⟩

end

end QSampVerif.HNTest.NativeMeasurement
