import Theorems.Lem_QSampVerif_ProtocolCCZAcceptedForest
import Theorems.Lem_QSampVerif_CCZNativeOriginalStrictPhysicalNode

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation NativeFixedTranscript
open CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Cuts := 14*10

private theorem forestLocalRound {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (j : Fin R.nodes) (k : Fin Rounds) (h : j.val*Rounds+k.val < R.horizon) :
    R.localRound (j.val*Rounds+k.val) h = k := by
  apply Fin.ext
  change (j.val*Rounds+k.val)%Rounds = k.val
  rw [Nat.mul_comm j.val Rounds,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]

/-- Every original accepted physical forest path gives the chronological
use, syndrome and Bell guards on the exact native records of each node,
with the actual output keys shared between parents and children. -/
theorem acceptedForest_nativeGuards {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ)
    (a : Path P start R.horizon) (initial : Transcript) (hInit : initial.length = start)
    (last : NativeCCZKeyState v) :
    let tr := initial ++ (adaptiveRecords P next start R.horizon a initial).map Prod.snd
    let F := NativePacketPathFields.adaptive P next start R.horizon a initial
    let member (j : Fin (cczRootJobIndices R.jobs).length) := cczStateMembers (j.val*cczDistillationNodes depth) last.verifierState
    R.stateAt split tracks start cap tr = some last →
    ∃ keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3,
      (∀ j l r, keys j (.inl l) r = (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits) ∧
      ∀ j node,
        let L := R.originalCCZReplayBlock B hJobs j
        let K (p : CCZNodeAuxPacket) := L.originalPacketPad (.inr (node,p)) B.keyDigits
        let child i := keys j (node.childSource i)
        let A := originalNodeFieldSuffix F ((R.literalForestNodeEquiv (j,node)).val*Rounds)
        ∃ (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel),
          let E := originalNodeRetainedTapeEquiv R.π split tracks b bell
          let t := E (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
          (nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix A 1) R.π split tracks b).passes 0 Cuts t.1 ∧
          originalNodeSyndromePasses R.π cap A (originalNodeSyndromeKeys node (member j) split tracks R.π K child b) ∧
          (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix A 143) R.π bell).passes 0 11 t.2.2.1 ∧
          t.2.2.2.2.2 = keys j (.inr node) := by
  intro tr F member hAccept
  have hLength : tr.length = start+R.horizon := by
    simp only [tr,List.length_append,List.length_map,adaptiveRecords_length,hInit]
  have hAccept' : R.stateAt split tracks start cap (tr.take (start+R.horizon)) = some last := by
    rwa [← hLength,List.take_length]
  obtain ⟨trace,_,_,_,hStep⟩ := R.stateAt_literal_acceptedTrajectory split tracks start cap R.horizon tr
    hLength.ge le_rfl last hAccept'
  obtain ⟨_,keys,_,_,_,hLeaf,hNode⟩ := R.acceptedForest_recoverOriginal B hJobs hRoster split tracks start cap tr
    hLength.ge last hAccept'
  refine ⟨keys,hLeaf,?_⟩
  intro j node L K child A
  let rank := R.literalForestNodeEquiv (j,node)
  have hRank (k : Fin Rounds) : rank.val*Rounds+k.val < R.horizon := by
    have h := ((finProdFinEquiv : Fin R.nodes × Fin Rounds ≃ Fin (R.nodes*Rounds)) (rank,k)).isLt
    change k.val+Rounds*rank.val < R.nodes*Rounds at h
    rwa [Nat.mul_comm Rounds rank.val,Nat.add_comm] at h
  have hRaw (k : Fin Rounds) : (List.ofFn (A.raw k.val)).take cap = R.acceptedNodeClippedReplies start cap tr j node k := by
    have h := NativePacketPathFields.adaptive_raw_at P next start R.horizon a initial (rank.val*Rounds+k.val) (hRank k)
    dsimp only at h
    rw [hInit,List.getD_eq_getElem?_getD] at h
    change List.ofFn (A.raw k.val) = (tr[start+(rank.val*Rounds+k.val)]?.getD ([],[])).2 at h
    rw [h]
    unfold acceptedNodeClippedReplies
    cases tr[start+(rank.val*Rounds+k.val)]? <;> rfl
  have hWidth (k : Fin Rounds) : cczDistillationVerifiedWidth v k ≤ ((List.ofFn (A.raw k.val)).take cap).length := by
    have h := (hStep (rank.val*Rounds+k.val) (hRank k)).2
    rw [forestLocalRound R rank k (hRank k)] at h
    rw [hRaw k]
    exact h
  have hU (k : Fin Cuts) : nativeUseLayerGroupWidth v k ≤ ((List.ofFn (A.raw (1+k.val))).take cap).length := by
    let i : Fin Rounds := ⟨1+k.val,by have hk : k.val < 140 := k.isLt; change 1+k.val < 154; omega⟩
    rw [← cczDistillationVerifiedWidth_useLayer v k]
    exact hWidth i
  have hS : 36*(3*7^v) ≤ ((List.ofFn (A.raw 141)).take cap).length := hWidth ⟨141,by decide⟩
  have hB (g : Fin 11) : 2*(3*7^v) ≤ ((List.ofFn (A.raw (143+g.val))).take cap).length := by
    have h := hWidth (originalNodeDecoderRound g)
    unfold cczDistillationVerifiedWidth at h
    have hg : cczDistillationRoundAt (originalNodeDecoderRound g) = .decoderH g := cczDistillationRoundAt_hadamard g
    rw [hg] at h
    exact h
  obtain ⟨b,z,⟨hCert⟩,hRetained⟩ := hNode j node
  have hClipped : (fun k : Fin Rounds => (List.ofFn (A.raw k.val)).take cap) =
      R.acceptedNodeClippedReplies start cap tr j node := funext hRaw
  rw [← hClipped] at hCert
  obtain ⟨bell,hUse,hSyndrome,hDecoder,hRoot⟩ :=
    originalNodeRetainedTape_passes node (member j) R.π split tracks _ K child cap A b z.1 z.2 hU hS hB hCert
  exact ⟨b,bell,hUse,hSyndrome,hDecoder,hRoot.trans (funext hRetained).symm⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
