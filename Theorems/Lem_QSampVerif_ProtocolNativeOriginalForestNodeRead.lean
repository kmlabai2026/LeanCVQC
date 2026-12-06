import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestPositiveObserver
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRawAverage
import Theorems.Lem_QSampVerif_ProtocolCCZViewCallbacks

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection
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

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam k : ℕ} {C : TargetCircuit}

private abbrev Boundary (k : ℕ) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) k split tracks

/-- A failed original node already forces rejection on the full
verifier transcript, including at the original target decoder. -/
theorem protocolOriginalForestTargetOutput_reject_of_prefix
    (A : Boundary (Vfy := Vfy) (beforeCCZ := beforeCCZ) (Pprep := Pprep) (split := split) (tracks := tracks)
      (lam := lam) (C := C) k)
    (hView : ProtocolOriginalForestTargetView prior bank retained A)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (τ : Transcript) (hHead : A.prior <+: τ) (hRoom : τ.length ≤ prior.rounds (commonInput lam C))
    (hState : A.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) τ = none) :
    ∀ tr, τ <+: tr → protocolOriginalForestTargetOutput A tr = none := by
  intro tr hTr
  let x := commonInput lam C
  let cut := prior.rounds x
  by_cases ho : (Vfy.output (Vfy.view x A.tape tr)).isSome = true
  · have hTaken : (tr.take cut).take τ.length = τ := by
      rw [List.take_take,Nat.min_eq_left hRoom]
      exact (List.prefix_iff_eq_take.mp hTr).symm
    have hPref : A.prior <+: tr.take cut := hHead.trans (hTaken ▸ List.take_prefix _ _)
    have hComplete : (A.run.stateAt split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) (tr.take cut)).isSome = true := by
      have hp := hPrior A.tape tr ho
      rw [(hView.read (tr.take cut) hPref).2.2] at hp
      simpa only [Option.isSome_map] using hp
    have hPrefixState := A.run.stateAt_prefix_isSome split tracks (beforeCCZ.rounds x) (Vfy.msgBound x)
      τ.length (tr.take cut) hComplete
    rw [hTaken,hState] at hPrefixState
    cases hPrefixState
  · have hz : Vfy.output (Vfy.view x A.tape tr) = none := by
      cases h : Vfy.output (Vfy.view x A.tape tr) <;> simp_all
    unfold protocolOriginalForestTargetOutput
    rw [hz]
    rfl

private theorem history_at_cast_start {P : Prover} {l r count : ℕ} (h : l = r)
    (next : Transcript → Str) (q : Transcript) (raw : Path P l count) :
    adaptiveResourceHistory P next r count (h ▸ raw) q = adaptiveResourceHistory P next l count raw q := by
  cases h
  rfl

variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (member : Roots R → CCZPublicMembers (D lam C))
variable (j : Roots R) (node : CCZTreeNode (D lam C))

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev startClock := beforeCCZ.rounds (commonInput lam C)
private abbrev Gates (lam : ℕ) (C : TargetCircuit) := protocolFourGateSlots lam C
private abbrev Reports (lam : ℕ) (C : TargetCircuit) := protocolFourReportSlots lam C
private abbrev Pads (m : Roots R → CCZPublicMembers (D lam C)) (i : ℕ) :=
  R.originalCCZForestSlots lam C i m → Pad (Positions (V lam C))

variable (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) Vfy (commonInput lam C)
  (startClock (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (Gates lam C) (Reports lam C) split tracks lam C)

private theorem onNode_nextHistory {P : Prover}
    (p : Pads R member (rank R j node))
    (a : Path P (beforeCCZ.rounds (commonInput lam C)+rank R j node*Rounds) Rounds) :
    (onNode R member j node L p a).nextTranscript =
      adaptiveResourceHistory P (L.witness p).next (beforeCCZ.rounds (commonInput lam C)+rank R j node*Rounds) Rounds a
        (L.witness p).prior := by
  let A := L.witness p
  let W := onNode R member j node L p a
  let t := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm) j
  let st := beforeCCZ.rounds (commonInput lam C)
  have h := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) j node
  have hClock : st+rank R j node*Rounds = st+(A.run.literalForestNodeEquiv (t,node)).val*Rounds :=
    congrArg (fun r : ℕ => st+r*Rounds) h
  change adaptiveResourceHistory P A.next _ Rounds (hClock ▸ a) A.prior = _
  exact history_at_cast_start hClock A.next A.prior a

/-- Rejected raw node paths contribute the zero reader in the literal
original CCZ chronology. -/
theorem protocolOriginalForestTarget_nodeReject
    {P : Prover}
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C)
    (hData : ∀ p : Pads R member (rank R j node),
      ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let k := rank R j node
    let clock := st+k*Rounds
    ∀ (p : Pads R member k) (a : Path P clock Rounds),
      let w := L.witness p
      let τ := adaptiveResourceHistory P w.next clock Rounds a w.prior
      w.run.stateAt split tracks st (Vfy.msgBound x) τ = none →
      ∀ tr, τ <+: tr → protocolOriginalForestTargetOutput w tr = none := by
  intro x st k clock p a w τ hState
  have hLen : τ.length = st+(k+1)*Rounds := by
    rw [adaptiveResourceHistory_length,w.length,Nat.succ_mul,Nat.add_assoc]
  have hNodes : R.nodes = w.run.nodes :=
    congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes (D lam C))
      (L.originalJobs.trans w.jobs.symm)
  have hRank : k+1 ≤ R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  have hCut : τ.length ≤ st+w.run.horizon := by
    rw [hLen,NativeCCZRun.horizon,← hNodes]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hRank) _
  exact protocolOriginalForestTargetOutput_reject_of_prefix w (hData p).view hPrior τ
    (List.prefix_append _ _) (hCut.trans (hData p).clock.le) hState

/-- On the actual selected member and original retained keys, the
chosen positive observer reads precisely the same verifier output
after this node and the remaining original protocol rounds. -/
theorem protocolOriginalForestTarget_selectedReader
    {P : Prover} (read : Path P (beforeCCZ.rounds (commonInput lam C)+rank R j node*Rounds) Rounds →
      (m : Pick) → Pads R (currentMember R member j node m) (rank R j node+1) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O lam C → ℂ)) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let k := rank R j node
    let clock := st+k*Rounds
    let next := st+(k+1)*Rounds
    let count := prior.rounds x-next
    let remain := (targetReadRounds lam C).length
    let W (p : Pads R member k) := L.witness p
    let Cut (m : Pick) := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) (currentMember R member j node m) j node tracks
    let Later (m : Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (currentMember R member j node m) j node
    (∀ (a : Path P clock Rounds) (m : Pick) (q : Pads R (currentMember R member j node m) k) (s : NativeCCZKeyState (V lam C)),
      let B := selectedFamily R member j node L m
      let w := onNode R (currentMember R member j node m) j node B q a
      let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (currentMember R member j node m j)
      w.run.stateAt split tracks st (Vfy.msgBound x) w.nextTranscript = some s →
      cczStateMembers (w.root.val*cczDistillationNodes (D lam C)) s.verifierState w.node = w.member w.root w.node →
      ∃ A : Boundary (Vfy := Vfy) (beforeCCZ := beforeCCZ) (Pprep := Pprep) (split := split) (tracks := tracks)
          (lam := lam) (C := C) (k+1),
        A.tape = w.tape ∧ A.prior = w.nextTranscript ∧
        read a m ((Later m).symm (live,((Cut m) q).2)) =
          nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A) next (count+remain) A.prior) →
    ∀ (p : Pads R member k) (a : Path P clock Rounds) (s : NativeCCZKeyState (V lam C)),
      let w := W p
      let τ := adaptiveResourceHistory P w.next clock Rounds a w.prior
      let e := R.originalCCZRootIndexEquiv w.run (L.originalJobs.trans w.jobs.symm)
      let m := cczStateMembers ((e j).val*cczDistillationNodes (D lam C)) s.verifierState node
      let q := selectedPadEquiv R member j node lam C m p
      let live := (w.run.originalCCZReplayBlock w.layout w.jobs (e j)).liveTreePad w.layout.keyDigits s ∘
        node.retainedPacket (currentMember R member j node m j)
      w.run.stateAt split tracks st (Vfy.msgBound x) τ = some s →
      read a m ((Later m).symm (live,((Cut m) q).2)) =
        nativeAcceptedOutputLinear P w.next (protocolOriginalForestTargetOutput w) (clock+Rounds) (count+remain) τ := by
  intro x st k clock next count remain W Cut Later hRead p a s w τ e m q live hGuard
  let chosen := currentMember R member j node m
  let B := selectedFamily R member j node L m
  let z := B.witness q
  let b := onNode R chosen j node B q a
  have hz : z = w := selectedFamily_witness R member j node L m p
  have hbRun : b.run = z.run := rfl
  have hbTape : b.tape = z.tape := rfl
  have hbLayout : b.layout = z.layout := rfl
  have hTr : b.nextTranscript = τ := by
    change (onNode R chosen j node B q a).nextTranscript = _
    rw [onNode_nextHistory R chosen j node B q a]
    exact congrArg (fun x => adaptiveResourceHistory P x.next clock Rounds a x.prior) hz
  have hState : b.run.stateAt split tracks st (Vfy.msgBound x) b.nextTranscript = some s := by
    rw [hbRun,hz,hTr]
    exact hGuard
  have hm : cczStateMembers (b.root.val*cczDistillationNodes (D lam C)) s.verifierState b.node =
      b.member b.root b.node := by
    have hIndex : b.root.val = (e j).val := rfl
    have hMember : b.member b.root = chosen j := witnessMember_root R chosen j node B q
    rw [hIndex,hMember]
    exact (currentMember_at R member j node m).symm
  have hLive : b.nativeLayout.liveTreePad b.layout.keyDigits s ∘ node.retainedPacket (chosen j) = live := by
    have he : b.nativeLayout.liveTreePad b.layout.keyDigits s =
        (z.run.originalCCZReplayBlock z.layout z.jobs (R.originalCCZRootIndexEquiv z.run (B.originalJobs.trans z.jobs.symm) j)).liveTreePad z.layout.keyDigits s := rfl
    rw [he]
    exact congrArg (fun x => (x.run.originalCCZReplayBlock x.layout x.jobs
      (R.originalCCZRootIndexEquiv x.run (L.originalJobs.trans x.jobs.symm) j)).liveTreePad x.layout.keyDigits s ∘
        node.retainedPacket (chosen j)) hz
  obtain ⟨A,hTape,hPast,hA⟩ := hRead a m q s hState hm
  have hC : next = clock+Rounds := by dsimp only [next,clock]; rw [Nat.succ_mul,Nat.add_assoc]
  have hSender : A.next = w.next := by
    unfold OriginalCCZBoundaryRealization.next
    rw [hTape,hbTape,hz]
  have hOutput : protocolOriginalForestTargetOutput A = protocolOriginalForestTargetOutput w := by
    funext tr
    unfold protocolOriginalForestTargetOutput
    rw [hTape,hbTape,hz]
  rw [hLive,hSender,hOutput,hC,hPast,hTr] at hA
  exact hA

end

end QSampVerif.HNTest.NativeMeasurement
