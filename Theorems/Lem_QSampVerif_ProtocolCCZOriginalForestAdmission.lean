import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestActualSuccessor
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalLocalGuards

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 11000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

attribute [local irreducible] originalNodeRetainedTapeEquiv

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth) (j : Roots R) (node : CCZTreeNode depth)

private noncomputable abbrev rank := (R.literalForestNodeEquiv (j,node)).val

/-- One genuine admitted native path with the disclosed selection
realizes every next-boundary key on the same original raw path. -/
theorem next_of_admitted
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (raw : Path P (start+rank R j node*Rounds) Rounds)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n) (pick : Labels → Prop)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (onNode R member j node L p raw).run.π = π)
    (hFields : ∀ p, (onNode R member j node L p raw).publicFields = F)
    (hPick : ∀ p b, (onNode R member j node L p raw).selected b ↔ pick b)
    (old : R.originalCCZForestSlots lam C (rank R j node) member → Pad (Positions v)) (s : NativeCCZKeyState v) :
    let w := onNode R member j node L old raw
    w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some s →
    cczStateMembers (w.root.val*cczDistillationNodes depth) s.verifierState w.node = w.member w.root w.node →
    ∃ after : OriginalCCZPhysicalBoundaryFamily R member (rank R j node+1) V x start gates reports split tracks lam C,
      ReplaysNode R member j node L after raw := by
  intro w hState hMember
  have hBegin : w.run.stateAt split tracks start (V.msgBound x) (w.nextTranscript.take w.clock) = some w.seed := by
    rw [w.nextTranscript_prefix]
    exact w.state
  have hEnd : w.run.stateAt split tracks start (V.msgBound x)
      (w.nextTranscript.take (start+((w.run.literalForestNodeEquiv (w.root,w.node)).val+1)*Rounds)) = some s := by
    rw [← w.nextTranscript_length,List.take_length]
    exact hState
  obtain ⟨b,bell,hSelected,hGuard,_⟩ := w.run.stateAt_literalPreparedNode_guards w.layout w.jobs w.roster
    split tracks start (V.msgBound x) w.nextTranscript w.root w.node w.member w.keys w.seed s w.publicFields
    w.nextTranscript_length.ge hBegin hEnd w.frontier w.nextTranscript_clipped hMember
  have hChosen : ∀ p, (onNode R member j node L p raw).selected (b,bell) :=
    fun p => (hPick p (b,bell)).2 ((hPick old (b,bell)).1 hSelected)
  let psi := originalNodeRetainedTapeEquiv π split tracks b bell
  let actual := psi w.oldKeys
  let u : OriginalNodeUnopenedKeys v := fun _ _ _ => ⟨0,0⟩
  have hF : originalNodeTapeGuards π split tracks (V.msgBound x) F w.oldKeys.1 w.oldKeys.2.1 w.oldKeys.2.2 (b,bell) := by
    have h := hGuard
    change originalNodeTapeGuards w.run.π split tracks (V.msgBound x) w.publicFields w.oldKeys.1 w.oldKeys.2.1
      w.oldKeys.2.2 (b,bell) at h
    exact (congrArg₂ (fun π F => originalNodeTapeGuards π split tracks (V.msgBound x)
      F w.oldKeys.1 w.oldKeys.2.1 w.oldKeys.2.2 (b,bell)) (hCode old) (hFields old)) ▸ h
  have hK := psi.symm_apply_apply w.oldKeys
  have hCond := (originalNodeTapeGuards_retainedTape π split tracks (V.msgBound x) F (b,bell)
    actual.1 actual.2.1 actual.2.2.1 actual.2.2.2.1 actual.2.2.2.2.1 actual.2.2.2.2.2).1
  have hF' : originalNodeTapeGuards π split tracks (V.msgBound x) F
      (psi.symm actual).1 (psi.symm actual).2.1 (psi.symm actual).2.2 (b,bell) := by
    rw [hK]
    exact hF
  refine next R member j node L raw π F (b,bell) actual.1 actual.2.1 actual.2.2.1 actual.2.2.2.1 actual.2.2.2.2.1
    u hUse hSyn hBell hCode hFields hChosen ?_
  intro l'
  exact (originalNodeTapeGuards_retainedTape π split tracks (V.msgBound x) F (b,bell)
    actual.1 actual.2.1 actual.2.2.1 actual.2.2.2.1 actual.2.2.2.2.1 l').2 (hCond hF')

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
