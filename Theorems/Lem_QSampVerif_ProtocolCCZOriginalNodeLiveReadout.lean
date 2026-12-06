import Theorems.Lem_QSampVerif_ProtocolCCZOriginalLocalGuards
import Theorems.Lem_QSampVerif_ProtocolCCZForestNativeGuards
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeAcceptedAverage
import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeUsePads originalNodeSyndromeKeys

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

/-- Read the original clipped replies from the same adaptive native
path used by its strict guard and full ciphertext replay. -/
theorem originalNodeClippedReplies_adaptive {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (prior : Transcript)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let begin := start+rank*Rounds
    prior.length = begin → ∀ a : Path P begin Rounds,
      let τ := adaptiveResourceHistory P next begin Rounds a prior
      let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive P next begin Rounds a prior) 0
      ∀ k : Fin Rounds, R.acceptedNodeClippedReplies start cap τ j node k = (List.ofFn (F.raw k.val)).take cap := by
  intro rank begin hPrior a τ F k
  let fields := NativePacketPathFields.adaptive P next begin Rounds a prior
  have h := NativePacketPathFields.adaptive_raw_at P next begin Rounds a prior k.val k.isLt
  dsimp only at h
  change _ = (τ.getD (prior.length+k.val) ([],[])).2 at h
  have hFields : List.ofFn (F.raw k.val) = List.ofFn (fields.raw k.val) :=
    congrArg (fun i => List.ofFn (fields.raw i)) (Nat.zero_add k.val)
  rw [hFields,show List.ofFn (fields.raw k.val) = _ from h,List.getD_eq_getElem?_getD,hPrior]
  have hi : start+(rank*Rounds+k.val) = begin+k.val := (Nat.add_assoc ..).symm
  change (((τ[start+(rank*Rounds+k.val)]?).map Prod.snd).getD []).take cap =
    ((τ[begin+k.val]?.getD ([],[])).2).take cap
  rw [hi]
  cases τ[begin+k.val]? <;> rfl

/-- On a fixed literal raw node path, condition the original admitted
readout on its selected members and its surviving pad. The unique
passing decoded refinement gives exactly that same physical density. -/
theorem originalNodeRetainedKeyReadout_eq {v depth ambient lam reports : ℕ} {C : TargetCircuit}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (prover : Prover) (next : Transcript → Str) (prior : Transcript)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (ψ : QState prover.n) (live : RegisterKeys v 3)
    (read : Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let begin := start+rank*Rounds
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    prior.length = begin →
    R.stateAt split tracks start cap prior = some seed →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    ∀ a : Path prover begin Rounds,
      let τ := adaptiveResourceHistory prover next begin Rounds a prior
      let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive prover next begin Rounds a prior) 0
      let D := amplitudeDensity ((adaptiveRecords prover next begin Rounds a prior).foldl replayRecord ψ)
      let admissible := ∃ s, R.stateAt split tracks start cap τ = some s ∧
        cczStateMembers first s.verifierState node = member j node ∧
        P.liveTreePad B.keyDigits s ∘ node.retainedPacket (member j) = live
      (if admissible then read D else 0) =
        ∑ b : Labels,
          if (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i)) ∧
              (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2 = live then
            read (originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ)
          else 0 := by
  intro rank begin first P K child old ord hPrior hSeed hFrontier a τ F D admissible
  let guard (b : Labels) := originalNodeTapeGuards R.π split tracks cap F old.1 old.2.1 old.2.2 b
  let pick (b : Labels) := (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i)) ∧
    (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2 = live
  have hLen : τ.length = start+(rank+1)*Rounds := by
    rw [adaptiveResourceHistory_length,hPrior,Nat.succ_mul,Nat.add_assoc]
  have hTakeEnd : τ.take (start+(rank+1)*Rounds) = τ := by rw [← hLen,List.take_length]
  have hTakeStart : τ.take (start+rank*Rounds) = prior := by
    change τ.take begin = prior
    rw [← hPrior]
    exact List.take_append_length
  have hAt : R.stateAt split tracks start cap (τ.take (start+rank*Rounds)) = some seed := hTakeStart.symm ▸ hSeed
  have hRaw := R.originalNodeClippedReplies_adaptive prover next start cap prior j node hPrior a
  have hGuard : admissible ↔ ∃ b : Labels, pick b ∧ guard b := by
    constructor
    · rintro ⟨s,hs,hm,hk⟩
      obtain ⟨b,z,hMember,hPass,hPad⟩ := R.stateAt_literalPreparedNode_guards B hJobs hRoster split tracks start cap τ
        j node member keys seed s F hLen.ge hAt (hTakeEnd.symm ▸ hs) hFrontier hRaw hm
      exact ⟨(b,z),⟨hMember,hPad.trans hk⟩,hPass⟩
    · rintro ⟨⟨b,z⟩,⟨hMember,hk⟩,hPass⟩
      obtain ⟨s,hs,hm,hPad⟩ := R.stateAt_literalPreparedNode_of_guards (reports := reports) B hJobs hRoster split tracks start cap τ
        j node member keys seed F b z hUse hSyn hBell hLen.ge hAt hFrontier hRaw hMember hPass
      exact ⟨s,hTakeEnd ▸ hs,hm,hPad.trans hk⟩
  have hTest (b : Labels) : (if pick b then read (originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ) else 0) =
      if pick b ∧ guard b then read D else 0 := by
    by_cases hp : pick b
    · rw [if_pos hp]
      by_cases hg : guard b
      · rw [if_pos ⟨hp,hg⟩]
        obtain ⟨s,hs,_,_⟩ := hGuard.mpr ⟨b,hp,hg⟩
        have hAll := (R.acceptedNodePrefix_schedule_complete split tracks prover next start cap
          (R.literalForestNodeEquiv (j,node)) a prior hPrior s hs).1
        have h := originalNodeRefinedPhysicalDensity_eq_ite prover next begin Rounds 0 a prior hAll
          (Nat.zero_add Rounds).le R.π split tracks cap old b ψ
        dsimp only at h
        rw [List.drop_zero,List.take_of_length_le (adaptiveRecords_length prover next begin Rounds a prior).le,
          if_pos hg] at h
        exact congrArg read h
      · rw [if_neg (fun h => hg h.2)]
        rw [originalNodeRefinedPhysicalDensity_zero_of_guard R.π split tracks cap F old b ψ hg,map_zero]
    · rw [if_neg hp,if_neg (fun h => hp h.1)]
  change (if admissible then read D else 0) = ∑ b : Labels, if pick b then _ else 0
  simp only [hTest]
  by_cases hb : ∃ b : Labels, pick b ∧ guard b
  · rw [if_pos (hGuard.mpr hb)]
    obtain ⟨b,hb⟩ := hb
    rw [Finset.sum_eq_single b,if_pos hb]
    · intro c _ hc
      apply if_neg
      intro hc'
      exact hc (originalNodeTapeGuards_unique R.π split tracks cap F old.1 old.2.1 old.2.2 hc'.2 hb.2)
    · simp
  · rw [if_neg (fun h => hb (hGuard.mp h))]
    exact (Finset.sum_eq_zero fun b _ => if_neg (fun h => hb ⟨b,h⟩)).symm

/-- Schedule the same positive native continuation at the actual retained
key, then sum over the unique admissible key group. -/
theorem originalNodeRetainedReadout_eq {v depth ambient lam reports : ℕ} {C : TargetCircuit}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (prover : Prover) (next : Transcript → Str) (prior : Transcript)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (ψ : QState prover.n)
    (read : RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let begin := start+rank*Rounds
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    prior.length = begin →
    R.stateAt split tracks start cap prior = some seed →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    ∀ a : Path prover begin Rounds,
      let τ := adaptiveResourceHistory prover next begin Rounds a prior
      let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive prover next begin Rounds a prior) 0
      let D := amplitudeDensity ((adaptiveRecords prover next begin Rounds a prior).foldl replayRecord ψ)
      ((R.stateAt split tracks start cap τ).elim 0
        (fun s => if cczStateMembers first s.verifierState node = member j node then
            read (P.liveTreePad B.keyDigits s ∘ node.retainedPacket (member j)) D else 0)) =
        ∑ b : Labels,
          if ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i) then
            read (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2
              (originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ)
          else 0 := by
  intro rank begin first P K child old ord hPrior hSeed hFrontier a τ F D
  let after := R.stateAt split tracks start cap τ
  let keep (s : NativeCCZKeyState v) := P.liveTreePad B.keyDigits s ∘ node.retainedPacket (member j)
  let chosen (s : NativeCCZKeyState v) := cczStateMembers first s.verifierState node = member j node
  let chosenRefinement (b : Labels) := ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i)
  let refinedKey (b : Labels) := (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2
  let refined (b : Labels) := originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ
  have hCell (l : RegisterKeys v 3) :
      (if ∃ s, after = some s ∧ chosen s ∧ keep s = l then read l D else 0) =
        ∑ b : Labels, if chosenRefinement b ∧ refinedKey b = l then read l (refined b) else 0 :=
    R.originalNodeRetainedKeyReadout_eq B hJobs hRoster split tracks start cap j node member keys seed prover next prior
      hUse hSyn hBell ψ l (read l) hPrior hSeed hFrontier a
  have hLeft : after.elim 0 (fun s => if chosen s then read (keep s) D else 0) =
      ∑ l : RegisterKeys v 3, if ∃ s, after = some s ∧ chosen s ∧ keep s = l then read l D else 0 := by
    clear hCell
    cases after with
    | none => simp
    | some s =>
      by_cases hChoose : chosen s
      · simp only [Option.elim,Option.some.injEq,exists_eq_left',hChoose,if_true,true_and]
        symm
        calc
          _ = (if keep s = keep s then read (keep s) D else 0) :=
            Finset.sum_eq_single_of_mem (f := fun l => if keep s = l then read l D else 0)
              (keep s) (Finset.mem_univ _) (fun l _ hl => if_neg (Ne.symm hl))
          _ = _ := if_pos rfl
      · simp [hChoose]
  have hRight (b : Labels) :
      (∑ l : RegisterKeys v 3, if chosenRefinement b ∧ refinedKey b = l then read l (refined b) else 0) =
        if chosenRefinement b then read (refinedKey b) (refined b) else 0 := by
    by_cases hb : chosenRefinement b
    · simp only [hb,true_and,if_true]
      calc
        _ = (if refinedKey b = refinedKey b then read (refinedKey b) (refined b) else 0) :=
          Finset.sum_eq_single_of_mem (f := fun l => if refinedKey b = l then read l (refined b) else 0)
            (refinedKey b) (Finset.mem_univ _) (fun l _ hl => if_neg (Ne.symm hl))
        _ = _ := if_pos rfl
    · simp [hb]
  change after.elim 0 (fun s => if chosen s then read (keep s) D else 0) = _
  rw [hLeft]
  simp only [hCell]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => hRight b

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
