import Theorems.Lem_QSampVerif_ProtocolCCZForestNativeGuards
import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeRecords

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation NativeFixedTranscript
open CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeUsePads originalNodeSyndromeKeys

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Cuts := 14*10

/-- On an accepted original forest, the guarded node expansions give
the exact complete adaptive replies on each successive physical window.
Their retained key is the one used by every later parent and at the
frozen original target root. -/
theorem acceptedForest_physicalReplay {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ)
    (a : Path P start R.horizon) (initial : Transcript) (hInit : initial.length = start)
    (last : NativeCCZKeyState v) :
    let records := adaptiveRecords P next start R.horizon a initial
    let tr := initial ++ records.map Prod.snd
    let F := NativePacketPathFields.adaptive P next start R.horizon a initial
    let member (j : Fin (cczRootJobIndices R.jobs).length) := cczStateMembers (j.val*cczDistillationNodes depth) last.verifierState
    R.stateAt split tracks start cap tr = some last →
    ∃ keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3,
      (∀ j l r, keys j (.inl l) r = (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits) ∧
      (∀ (positive : 0 < depth) j,
        let L := R.originalCCZReplayBlock B hJobs j
        let first := j.val*cczDistillationNodes depth
        last.live (targetCCZRootPlacement L positive first last)
          (targetCCZRootOrigin L positive first last B.keyDigits) = keys j (.inr (cczTreeRoot positive))) ∧
      ∀ j node,
        let L := R.originalCCZReplayBlock B hJobs j
        let K (p : CCZNodeAuxPacket) := L.originalPacketPad (.inr (node,p)) B.keyDigits
        let child i := keys j (node.childSource i)
        let k := (R.literalForestNodeEquiv (j,node)).val*Rounds
        let A := originalNodeFieldSuffix F k
        ∃ (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel),
          let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix A 1) R.π split tracks b
          let E := originalNodeRetainedTapeEquiv R.π split tracks b bell
          let t := E (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
          let S := originalNodeSyndromeKeys node (member j) split tracks R.π K child b
          t.2.2.2.2.2 = keys j (.inr node) ∧
          ∀ ψ : QState P.n,
            originalNodePhysicalAfterUse R.π cap A S bell t.2.2.1
              (nativePacketPhysicalSuffix (nativeUseLayerGroupWidth v) use.step use.msg use.raw use.select use.accept 0 Cuts t.1
                (amplitudeDensity (answerOperator (A.step 0) (A.msg 0) (A.raw 0) *ᵥ ψ))) =
              amplitudeDensity (((records.drop k).take Rounds).foldl replayRecord ψ) := by
  intro records tr F member hAccept
  have hSchedule := R.acceptedForest_schedule_complete split tracks P next start cap a initial hInit last hAccept
  obtain ⟨keys,hLeaf,hRoot,hNode⟩ := R.acceptedForest_nativeGuards B hJobs hRoster split tracks P next start cap a initial hInit
    last hAccept
  refine ⟨keys,hLeaf,hRoot,?_⟩
  intro j node L K child k A
  let rank := R.literalForestNodeEquiv (j,node)
  have hWin : k+Rounds ≤ R.horizon := by
    change rank.val*Rounds+Rounds ≤ R.nodes*Rounds
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ rank.isLt
  have hNonempty : R.horizon ≠ 0 := by
    intro hz
    rw [hz] at hWin
    have hp : 0 < Rounds := by decide
    omega
  have hAll : start+R.horizon ≤ P.steps.length := hSchedule.resolve_left hNonempty
  obtain ⟨b,bell,hUse,hSyndrome,hDecoder,hKeep⟩ := hNode j node
  refine ⟨b,bell,?_,?_⟩
  · exact hKeep
  intro ψ
  let t := originalNodeRetainedTapeEquiv R.π split tracks b bell
    (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
  let S := originalNodeSyndromeKeys node (member j) split tracks R.π K child b
  have h := originalNodeNativeAdaptive_density P next start R.horizon k a initial hAll hWin R.π split tracks b cap t.1 S bell t.2.2.1 ψ
  dsimp only at h
  exact h.trans (if_pos ⟨hUse,hSyndrome,hDecoder⟩)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
