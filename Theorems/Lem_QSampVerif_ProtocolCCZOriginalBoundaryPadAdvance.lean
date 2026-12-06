import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadView
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalOutsideGroupSplit
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadSlots

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZNodeRealization

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZNodeRealization v depth ambient lam C P V x start gates reports split tracks)

/-- The original updated live pad read at the next forest cut, including
the same untouched target key table. -/
theorem nextBoundary_physicalPad (last : NativeCCZKeyState v) (live : RegisterKeys v 3)
    (hState : w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some last)
    (hFrontier : w.run.OriginalCCZForestFrontier w.layout w.jobs w.member
      (Function.update w.keys w.root (Function.update (w.keys w.root) (.inr w.node) live))
      ((w.run.literalForestNodeEquiv (w.root,w.node)).val+1) last)
    (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)) :
    let W := w.toNextBoundary last live hState hFrontier
    let old : w.run.OriginalCCZForestSlot lam C → Pad (Positions v) := fun a =>
      match a with
      | .inl (j,r) => (w.run.originalCCZReplayBlock w.layout w.jobs j).liveTreePad w.layout.keyDigits w.seed r
      | .inr r => fresh r
    (∀ p : w.run.OriginalCCZForestOutside (lam := lam) (C := C) w.member w.root w.node,
      W.physicalPad fresh p.val = old p.val) ∧
    (∀ r, W.physicalPad fresh (.inl (w.root,w.node.retainedPacket (w.member w.root) r)) = live r) := by
  intro W old
  let R := w.run
  let j := w.root
  let node := w.node
  let member := w.member
  let k := (R.literalForestNodeEquiv (j,node)).val
  let out := R.originalCCZForestOutsideGroupEquiv (lam := lam) (C := C) member j node
  have hLiveNext (q : Fin (cczRootJobIndices R.jobs).length) (a : MagicSource depth)
      (h : a ∈ R.originalCCZOutsideSources j node q) :
      a ∈ cczLiveSources (R.originalCCZTreePrefix (k+1) q) := by
    have hOld := ((R.originalCCZOutsideSources_mem (lam := lam) (C := C) member j node q a).mp h).1
    by_cases hq : q = j
    · subst q
      have hKeep : a ∈ cczLiveSources (R.originalCCZTreePrefix k j) \ node.childSources := by
        simpa only [NativeCCZRun.originalCCZOutsideSources,if_true] using h
      rw [(R.originalCCZTreePrefix_next node (j := j)).2,cczLiveSources_next (R.originalCCZTreePrefix_next node (j := j)).1]
      exact Finset.mem_insert_of_mem hKeep
    · rwa [R.originalCCZTreePrefix_other hq node]
  have hNextRank (q : Fin (cczRootJobIndices R.jobs).length) (a : CCZTreeNode depth)
      (h : a ∈ R.originalCCZOutsideSupplies j node q) : k+1 ≤ (R.literalForestNodeEquiv (q,a)).val := by
    by_contra! hPast
    have hClosed := (R.mem_originalCCZTreePrefix (k+1) q a).2 hPast
    have hOld := ((R.originalCCZOutsideSupplies_mem (lam := lam) (C := C) member j node q a).mp h).1
    by_cases hq : q = j
    · subst q
      have hStay : a ∈ (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1) := by
        simpa only [NativeCCZRun.originalCCZOutsideSupplies,if_true] using h
      exact R.originalCCZTreeRest_disjointPrefix (k+1) j hClosed ((R.treeRest_atNode j node).2.symm ▸ hStay)
    · exact R.originalCCZTreeRest_disjointPrefix k q ((R.originalCCZTreePrefix_other hq node) ▸ hClosed) hOld
  constructor
  · intro p
    obtain ⟨⟨g,r⟩,rfl⟩ := out.surjective p
    rcases g with (⟨q,source,hOld,hOutside⟩|⟨q,⟨n,hOld,hOutside⟩,t⟩)|target
    ·
        have h := (R.originalCCZOutsideSources_mem (lam := lam) (C := C) member j node q source).2 ⟨hOld,hOutside⟩
        change W.physicalPad fresh (.inl (q,source.packet (member q) r)) =
          (R.originalCCZReplayBlock w.layout w.jobs q).liveTreePad w.layout.keyDigits w.seed (source.packet (member q) r)
        have hNow := W.physicalPad_live fresh q source (hLiveNext q source h) r
        have hBefore := w.frontier.livePads q source hOld r
        refine hNow.trans (Eq.trans ?_ hBefore.symm)
        change Function.update w.keys j (Function.update (w.keys j) (.inr node) live) q source r = w.keys q source r
        by_cases hq : q = j
        · subst q
          have hn : source ≠ .inr node := by
            rintro rfl
            exact (Nat.lt_irrefl k) ((R.mem_originalCCZTreePrefix k j node).1 (mem_cczLiveSources.mp hOld).1)
          rw [Function.update_self,Function.update_of_ne hn]
        · rw [Function.update_of_ne hq]
    ·
        let aux := t.nodePacket r
        have h := (R.originalCCZOutsideSupplies_mem (lam := lam) (C := C) member j node q n).2 ⟨hOld,hOutside⟩
        have hLater := hNextRank q n h
        change W.physicalPad fresh (.inl (q,.inr (n,aux))) =
          (R.originalCCZReplayBlock w.layout w.jobs q).liveTreePad w.layout.keyDigits w.seed (.inr (n,aux))
        exact (W.physicalPad_aux fresh q n hLater aux).trans (w.frontier.freshPads q n (Nat.le_of_succ_le hLater) aux).symm
    · rfl
  · intro r
    have h : (.inr node : MagicSource depth) ∈ cczLiveSources (R.originalCCZTreePrefix (k+1) j) := by
      rw [(R.originalCCZTreePrefix_next node (j := j)).2,cczLiveSources_next (R.originalCCZTreePrefix_next node (j := j)).1]
      exact Finset.mem_insert_self _ _
    have he := W.physicalPad_live fresh j (.inr node) h r
    change W.physicalPad fresh (.inl (j,node.retainedPacket (member j) r)) =
      Function.update w.keys j (Function.update (w.keys j) (.inr node) live) j (.inr node) r at he
    rwa [Function.update_self,Function.update_self] at he

end QSampVerif.TriorthogonalCCZ.OriginalCCZNodeRealization
