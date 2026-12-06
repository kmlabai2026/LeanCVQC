import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeNextRealization
import Theorems.Lem_QSampVerif_CCZNativeOriginalClearWitness
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalPastMembers

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 10600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

/-- One actual admitted original controller and verifier prefix at a
full forest ledger boundary. Its future sender is the original verifier. -/
structure OriginalCCZBoundaryRealization (v depth ambient lam : ℕ) (C : TargetCircuit)
    (V : ClassicalVerifier) (x : Str) (start gates reports past : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) where
  run : NativeCCZRun v depth ambient
  layout : TargetAcceptedLayout v depth ambient lam C
  jobs : run.jobs = protocolPreparationJobs lam C
  roster : layout.roster = run.roster
  member : Roots run → CCZPublicMembers depth
  keys : Roots run → MagicSource depth → RegisterKeys v 3
  seed : NativeCCZKeyState v
  tape : Str
  prior : Transcript
  length : prior.length = start+past*Rounds
  state : run.stateAt split tracks start (V.msgBound x) prior = some seed
  frontier : run.OriginalCCZForestFrontier layout jobs member keys past seed
  sender : ∀ t : Transcript, prior <+: t → ∀ h : t.length-start < run.horizon,
    V.next (V.view x tape t) =
      ((run.stateAt split tracks start (V.msgBound x) t).map
        (run.command split tracks (t.length-start) gates reports h)).getD []

namespace OriginalCCZBoundaryRealization

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)

/-- At a specified ledger node, select the actual native raw path and a
new public member compatible with the already disclosed prefix. -/
noncomputable def onNode (P : Prover) (j : Roots w.run) (node : CCZTreeNode depth)
    (hPast : (w.run.literalForestNodeEquiv (j,node)).val = past)
    (member : Roots w.run → CCZPublicMembers depth)
    (hMember : ∀ j n, (w.run.literalForestNodeEquiv (j,n)).val < past → w.member j n = member j n)
    (raw : Path P (start+past*Rounds) Rounds) :
    OriginalCCZNodeRealization v depth ambient lam C P V x start gates reports split tracks where
  run := w.run
  layout := w.layout
  jobs := w.jobs
  roster := w.roster
  root := j
  node := node
  member := member
  keys := w.keys
  seed := w.seed
  tape := w.tape
  prior := w.prior
  length := w.length.trans (congrArg (fun i => start+i*Rounds) hPast.symm)
  state := w.state
  frontier := hPast.symm ▸ w.run.originalCCZForestFrontier_of_pastMembers w.layout w.jobs past w.member member
    hMember w.keys w.seed w.frontier
  sender := w.sender
  raw := hPast.symm ▸ raw

end OriginalCCZBoundaryRealization

namespace OriginalCCZNodeRealization

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {prover : Prover}
variable {V : ClassicalVerifier} {x : Str} {start gates reports : ℕ}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZNodeRealization v depth ambient lam C prover V x start gates reports split tracks)

/-- One guarded native node gives a full next-boundary realization with
the exact updated original keys and the same actual verifier tape. -/
noncomputable def toNextBoundary (last : NativeCCZKeyState v) (live : RegisterKeys v 3)
    (hState : w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some last)
    (hFrontier : w.run.OriginalCCZForestFrontier w.layout w.jobs w.member
      (Function.update w.keys w.root (Function.update (w.keys w.root) (.inr w.node) live))
      ((w.run.literalForestNodeEquiv (w.root,w.node)).val+1) last) :
    OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports
      ((w.run.literalForestNodeEquiv (w.root,w.node)).val+1) split tracks where
  run := w.run
  layout := w.layout
  jobs := w.jobs
  roster := w.roster
  member := w.member
  keys := Function.update w.keys w.root (Function.update (w.keys w.root) (.inr w.node) live)
  seed := last
  tape := w.tape
  prior := w.nextTranscript
  length := w.nextTranscript_length
  state := hState
  frontier := hFrontier
  sender := fun t ht h => w.sender t (w.nextTranscript_prefix ▸ (List.take_prefix _ _).trans ht) h

end OriginalCCZNodeRealization

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {prover : Prover}
variable {V : ClassicalVerifier} {x : Str} {start gates reports : ℕ}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}

/-- Reuse one compatible original consumed-mask refinement for every
retained key and every previously admitted unopened-pad witness. -/
theorem originalCCZBoundaryRealizations_of_guards
    (w : OriginalNodeUnopenedKeys v → OriginalNodeOpenedKeys v →
      OriginalCCZNodeRealization v depth ambient lam C prover V x start gates reports split tracks)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields prover.n) (b : Labels)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports) (hSyn : 36*(3*7^v) ≤ reports)
    (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ u p, (w u p).run.π = π) (hKey : ∀ u p, (w u p).oldKeys = p)
    (hFields : ∀ u p, (w u p).publicFields = F) (hSelected : ∀ u p, (w u p).selected b)
    (hGuard : ∀ r i l, let p := (originalNodeRetainedTapeEquiv π split tracks b.1 b.2).symm (q,s,d,r,i,l)
      originalNodeTapeGuards π split tracks (V.msgBound x) F p.1 p.2.1 p.2.2 b) :
    ∀ (u : OriginalNodeUnopenedKeys v) (r : Lower v) (i : Inactive v) (l : RegisterKeys v 3),
      let p := (originalNodeRetainedTapeEquiv π split tracks b.1 b.2).symm (q,s,d,r,i,l)
      let z := w u p
      let rank := (z.run.literalForestNodeEquiv (z.root,z.node)).val
      ∃ W : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports (rank+1) split tracks,
        W.run = z.run ∧ W.layout = z.layout ∧ W.tape = z.tape ∧ W.prior = z.nextTranscript ∧
          z.nativeLayout.liveTreePad z.layout.keyDigits W.seed ∘ z.node.retainedPacket (z.member z.root) = l := by
  intro u r i l p z rank
  have hp : z.oldKeys = (originalNodeRetainedTapeEquiv z.run.π split tracks b.1 b.2).symm (q,s,d,r,i,l) := by
    rw [hCode u p,hKey u p]
  have h : originalNodeTapeGuards z.run.π split tracks (V.msgBound x) z.publicFields
      z.oldKeys.1 z.oldKeys.2.1 z.oldKeys.2.2 b := by
    rw [hCode u p,hKey u p,hFields u p]
    exact hGuard r i l
  obtain ⟨last,hLast,_,hLive,hFrontier⟩ := z.next_of_retainedTape b q s d r i l hUse hSyn hBell
    (hSelected u p) hp h
  exact ⟨z.toNextBoundary last l hLast hFrontier,rfl,rfl,rfl,rfl,hLive⟩

end QSampVerif.TriorthogonalCCZ
