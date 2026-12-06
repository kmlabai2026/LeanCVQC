import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestActualReadout
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeCovariance

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth) (j : Roots R) (node : CCZTreeNode depth)

noncomputable section

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Pads (S : Set (R.OriginalCCZForestSlot lam C)) := S → Pad (Positions v)

/-- Starting from one actual admitted native node, its next observed
physical pad table is the retained key together with exactly the
previous outside part of the physical uniform tape. -/
theorem admitted_onNextPad
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (p : Pads R (R.originalCCZForestSlots lam C (rank R j node) member))
    (raw : Path P (start+rank R j node*Rounds) Rounds) (s : NativeCCZKeyState v) :
    let w := onNode R member j node L p raw
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member j)
    w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some s →
    cczStateMembers (w.root.val*cczDistillationNodes depth) s.verifierState node = member j node →
    ∃ W : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports (rank R j node+1) split tracks,
      W.run = w.run ∧ W.layout = w.layout ∧ W.tape = w.tape ∧ W.prior = w.nextTranscript ∧ W.seed = s ∧
      OriginalCCZBoundaryOnPad R member W (D.symm (live,(E p).2)) (L.fresh p) := by
  intro w E D live hFinal hMember
  let prev := L.witness p
  let hJobs : R.jobs = prev.run.jobs := L.originalJobs.trans prev.jobs.symm
  let e := R.originalCCZRootIndexEquiv prev.run hJobs
  let t := R.originalCCZForestSlotTransport (lam := lam) (C := C) prev.run hJobs
  have hm : w.member w.root = member j := witnessMember_root R member j node L p
  have hk : (w.run.literalForestNodeEquiv (w.root,w.node)).val = rank R j node :=
    R.literalForestNodeEquiv_of_jobs prev.run hJobs j node
  have hPick : cczStateMembers (w.root.val*cczDistillationNodes depth) s.verifierState w.node = w.member w.root w.node :=
    hMember.trans (congrArg (fun m => m w.node) hm.symm)
  have hKept : w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ w.node.retainedPacket (w.member w.root) = live := by
    change w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ w.node.retainedPacket (w.member w.root) =
      w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ w.node.retainedPacket (member j)
    exact congrArg (fun m => w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ w.node.retainedPacket m) hm
  have hS : w.run.stateAt split tracks start (V.msgBound x) (w.nextTranscript.take w.clock) = some w.seed := by
    rw [w.nextTranscript_prefix]
    exact w.state
  have hS' : w.run.stateAt split tracks start (V.msgBound x)
      (w.nextTranscript.take (start+((w.run.literalForestNodeEquiv (w.root,w.node)).val+1)*Rounds)) = some s := by
    rw [← w.nextTranscript_length,List.take_length]
    exact hFinal
  have hStep := w.run.originalNodeAcceptedFrontier_next w.layout w.jobs w.roster split tracks start (V.msgBound x)
    w.nextTranscript w.root w.node w.member w.keys w.seed s w.nextTranscript_length.ge hS hS' w.frontier hPick
  have hNext : w.run.OriginalCCZForestFrontier w.layout w.jobs w.member
      (Function.update w.keys w.root (Function.update (w.keys w.root) (.inr w.node) live))
      ((w.run.literalForestNodeEquiv (w.root,w.node)).val+1) s := by
    change (w.run.originalCCZReplayBlock w.layout w.jobs w.root).liveTreePad w.layout.keyDigits s ∘
      w.node.retainedPacket (w.member w.root) = live at hKept
    rw [hKept] at hStep
    exact hStep
  let z := w.toNextBoundary s live hFinal hNext
  let Z : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports (rank R j node+1) split tracks :=
    congrArg (·+1) hk ▸ z
  have hSame : Z.run = z.run ∧ Z.layout = z.layout ∧ Z.tape = z.tape ∧ Z.prior = z.prior ∧ Z.seed = z.seed ∧
      HEq Z.member z.member ∧ HEq Z.physicalPad z.physicalPad := by
    generalize congrArg (·+1) hk = η
    cases η
    exact ⟨rfl,rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩
  obtain ⟨hRun,hLayout,hTape,hPrior,hSeed,hMem,hPhysical⟩ := hSame
  have hj : prev.run.jobs = Z.run.jobs := congrArg NativeCCZRun.jobs hRun.symm
  refine ⟨Z,hRun,hLayout,hTape,hPrior,hSeed,⟨hJobs.trans hj,?_,?_⟩⟩
  · intro i n _
    have he : Z.member (R.originalCCZRootIndexEquiv Z.run (hJobs.trans hj) i) n = z.member (e i) n := by
      cases hRun
      exact congrArg (fun f => f (e i) n) (eq_of_heq hMem)
    exact he.trans (congrArg (fun q => member q n) (e.symm_apply_apply i))
  · intro a
    have he : Z.physicalPad (L.fresh p)
        (R.originalCCZForestSlotTransport Z.run (hJobs.trans hj) a.val) =
        z.physicalPad (L.fresh p) (t a.val) := by
      cases hRun
      exact congrArg (fun f => f (L.fresh p) (t a.val)) (eq_of_heq hPhysical)
    refine he.trans ?_
    let next := D.symm (live,(E p).2)
    have hD : D next = (live,(E p).2) := D.apply_symm_apply _
    obtain ⟨hOut,hLive⟩ := w.nextBoundary_physicalPad s live hFinal hNext (L.fresh p)
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    have hScope : a.val ∈ R.originalCCZForestParentSlots lam C j node (member j) ∪ J := by
      rw [← R.originalCCZForestSlots_next lam C member j node]
      exact a.property
    rcases hScope with ⟨u,hu⟩|ha
    · have hSlot : a.val = .inl (j,node.retainedPacket (member j) u) := hu.symm
      have he' : t a.val = .inl (w.root,w.node.retainedPacket (w.member w.root) u) :=
        (congrArg t hSlot).trans (congrArg (fun m => Sum.inl (w.root,w.node.retainedPacket m u)) hm.symm)
      have hParent := (congrArg (z.physicalPad (L.fresh p)) he').trans (hLive u)
      have hKey := R.originalCCZForestNextPadEquiv_parent (lam := lam) (C := C) member j node u next
      change (D next).1 u = _ at hKey
      rw [hD] at hKey
      exact hParent.trans (hKey.trans (congrArg next (Subtype.ext hSlot.symm)))
    · let ao : J := ⟨a.val,ha⟩
      have hOutMem := (R.originalCCZForestSlotTransport_outsideMem prev.run hJobs member j node a.val).2 ha
      have hOutMem' : t a.val ∈ w.run.OriginalCCZForestOutside (lam := lam) (C := C) w.member w.root w.node := by
        refine ⟨hOutMem.1,?_⟩
        intro hh
        exact hOutMem.2 ((congrArg (w.run.originalCCZForestNodeSlots lam C w.root w.node) hm) ▸ hh)
      let a' : R.originalCCZForestSlots lam C (rank R j node) member := ⟨a.val,ha.1⟩
      have hOld : prev.physicalPad (L.fresh p) (t a.val) = p a' := L.pad p a'
      have hView : (fun a : w.run.OriginalCCZForestSlot lam C =>
          match a with
          | .inl (j,r) => (w.run.originalCCZReplayBlock w.layout w.jobs j).liveTreePad w.layout.keyDigits w.seed r
          | .inr r => L.fresh p r) = prev.physicalPad (L.fresh p) := by
        funext a
        rcases a with ⟨j,r⟩|r <;> rfl
      have hRead := (R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks p).2.2 ao
      have hAfter := R.originalCCZForestNextPadEquiv_outside (lam := lam) (C := C) member j node next ao
      change (D next).2 ao = _ at hAfter
      rw [hD] at hAfter
      exact (hOut ⟨t a.val,hOutMem'⟩).trans ((congrFun hView (t a.val)).trans
        (hOld.trans (hRead.symm.trans (hAfter.trans (congrArg next (Subtype.ext rfl))))))

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
