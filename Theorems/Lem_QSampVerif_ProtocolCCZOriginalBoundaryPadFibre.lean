import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadAdvance

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZNodeRealization

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZNodeRealization v depth ambient lam C P V x start gates reports split tracks)

/-- A strict local refinement of the original reply yields a genuine
successor with precisely the exposed retained and untouched keys. -/
theorem nextBoundary_of_padFibre (b : Labels)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (r : Lower v) (i : Inactive v) (l : RegisterKeys v 3)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hPick : w.selected b)
    (hKey : w.oldKeys = (originalNodeRetainedTapeEquiv w.run.π split tracks b.1 b.2).symm (q,s,d,r,i,l))
    (hGuard : originalNodeTapeGuards w.run.π split tracks (V.msgBound x) w.publicFields
      w.oldKeys.1 w.oldKeys.2.1 w.oldKeys.2.2 b)
    (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)) :
    let rank := (w.run.literalForestNodeEquiv (w.root,w.node)).val
    let E := w.run.originalCCZForestNextPadEquiv (lam := lam) (C := C) w.member w.root w.node
    let outside : w.run.OriginalCCZForestOutside (lam := lam) (C := C) w.member w.root w.node → Pad (Positions v) :=
      fun p => match p.val with
        | .inl (j,a) => (w.run.originalCCZReplayBlock w.layout w.jobs j).liveTreePad w.layout.keyDigits w.seed a
        | .inr a => fresh a
    ∃ (last : NativeCCZKeyState v)
      (hState : w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some last)
      (hFrontier : w.run.OriginalCCZForestFrontier w.layout w.jobs w.member
        (Function.update w.keys w.root (Function.update (w.keys w.root) (.inr w.node) l))
        (rank+1) last),
      (fun p => (w.toNextBoundary last l hState hFrontier).physicalPad fresh p.val) = E.symm (l,outside) := by
  intro rank E outside
  obtain ⟨last,hState,_,_,hFrontier⟩ := w.next_of_retainedTape b q s d r i l hUse hSyn hBell hPick hKey hGuard
  refine ⟨last,hState,hFrontier,?_⟩
  let W := w.toNextBoundary last l hState hFrontier
  let pad (p : w.run.originalCCZForestSlots lam C (rank+1) w.member) := W.physicalPad fresh p.val
  obtain ⟨hOutside,hLive⟩ := w.nextBoundary_physicalPad last l hState hFrontier fresh
  apply E.injective
  rw [E.apply_symm_apply]
  change E pad = (l,outside)
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · exact (w.run.originalCCZForestNextPadEquiv_parent (lam := lam) (C := C) w.member w.root w.node a pad).trans (hLive a)
  · exact (w.run.originalCCZForestNextPadEquiv_outside (lam := lam) (C := C) w.member w.root w.node pad a).trans (hOutside a)

end QSampVerif.TriorthogonalCCZ.OriginalCCZNodeRealization
