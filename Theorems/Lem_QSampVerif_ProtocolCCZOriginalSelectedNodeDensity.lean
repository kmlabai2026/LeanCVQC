import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeLiveReadout
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeSend
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderDensity

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeRefinedPhysicalDensity

/-- An exact native refinement that passes the original local guards
produces the strict 154-round replay starting from the original live state. -/
theorem originalNodeLiteralPath_of_guard {v depth ambient lam n reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start cap : ℕ)
    (τ : Transcript) (j : Roots R) (node : CCZTreeNode depth)
    (member : Roots R → CCZPublicMembers depth) (keys : Roots R → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (F : NativePacketPathFields n)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    let raw := R.acceptedNodeClippedReplies start cap τ j node
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    (∀ k : Fin Rounds, raw k = (List.ofFn (F.raw k.val)).take cap) →
    (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (ord i)) →
    originalNodeTapeGuards R.π split tracks cap F old.1 old.2.1 old.2.2 (b,bell) →
    ∃ final : RegisterKeys v 42, Nonempty (P.HonestCCZNodeLiteralPath node (member j) first B.keyDigits
      (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final) := by
  intro rank first P K child old ord raw hFrontier hRaw hMember hGuard
  have hWidth (k : Fin Rounds) : cczDistillationVerifiedWidth v k ≤ (raw k).length := by
    rw [hRaw k]
    exact originalNodeTapeGuards_verifiedWidth R.π split tracks cap F old.1 old.2.1 old.2.2 (b,bell) hGuard k
  obtain ⟨hNode,hChild,hFresh,hCells,hEarlier⟩ := R.originalCCZForestFrontier_nodeInputs B hJobs member keys j node seed hFrontier
  obtain ⟨final,scalar,hLiteral,_⟩ := originalNodeTapeGuards_literalInputs node (member j) R.π split tracks ord K child cap F b bell
    hMember hGuard
  have hRecord : originalNodeClippedRecord v raw = originalNodeClippedRecord v (fun k => (List.ofFn (F.raw k.val)).take cap) :=
    congrArg (originalNodeClippedRecord v) (funext hRaw)
  exact ⟨final,P.originalStrictNode_keyPath_onClipped node (member j) first hNode B.keyDigits split tracks R.π R.orders
    hUse hSyn hBell child seed hFrontier.valid hChild hFresh hCells hEarlier raw hWidth final scalar (hRecord.symm ▸ hLiteral)⟩

/-- After grouping by physically selected members, each refined original
node density may use the common fixed public sender. The authenticated
guards and all original raw reply words are preserved. -/
theorem originalSelectedNodeRefinedDensity_eq {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x tape : Str) (start gates reports : ℕ)
    (j : Roots R) (node : CCZTreeNode depth)
    (member : Roots R → CCZPublicMembers depth) (keys : Roots R → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (prover : Prover) (prior : Transcript)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) (ψ : QState prover.n)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    let cap := V.msgBound x
    let begin := start+rank*Rounds
    let next (t : Transcript) := (V.next (V.view x tape t)).take cap
    let fixed := P.originalCCZSelectedNodeNext node (member j) split tracks begin gates reports cap
    prior.length = begin → R.stateAt split tracks start cap prior = some seed →
    (∀ t : Transcript, prior <+: t → ∀ h : t.length-start < R.horizon, V.next (V.view x tape t) =
      ((R.stateAt split tracks start cap t).map (R.command split tracks (t.length-start) gates reports h)).getD []) →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (ord i)) →
    ∀ a : Path prover begin Rounds,
      originalNodeRefinedPhysicalDensity R.π split tracks cap
        (originalNodeFieldSuffix (NativePacketPathFields.adaptive prover next begin Rounds a prior) 0) old (b,bell) ψ =
      originalNodeRefinedPhysicalDensity R.π split tracks cap
        (originalNodeFieldSuffix (NativePacketPathFields.adaptive prover fixed begin Rounds a prior) 0) old (b,bell) ψ := by
  intro rank P K child old ord cap begin next fixed hPrior hSeed hRoute hFrontier hSelected a
  let τ := adaptiveResourceHistory prover next begin Rounds a prior
  let fields := NativePacketPathFields.adaptive prover next begin Rounds a prior
  let virtual := NativePacketPathFields.adaptive prover fixed begin Rounds a prior
  let F := originalNodeFieldSuffix fields 0
  let F' := originalNodeFieldSuffix virtual 0
  have hRaw := R.originalNodeClippedReplies_adaptive prover next start cap prior j node hPrior a
  by_cases hg : originalNodeTapeGuards R.π split tracks cap F old.1 old.2.1 old.2.2 (b,bell)
  · obtain ⟨final,⟨path⟩⟩ := R.originalNodeLiteralPath_of_guard B hJobs split tracks start cap τ j node member keys seed F b bell
      hUse hSyn hBell hFrontier hRaw hSelected hg
    have hRecords := R.originalSelectedNodeRecords_onPath B hJobs hRoster split tracks V x tape start gates reports j node
      (member j) seed final prover prior hPrior hSeed hRoute a path
    change adaptiveRecords prover next begin Rounds a prior = adaptiveRecords prover fixed begin Rounds a prior at hRecords
    have hFields : fields = virtual := by
      unfold fields virtual NativePacketPathFields.adaptive
      rw [hRecords]
    exact congrArg (fun f => originalNodeRefinedPhysicalDensity R.π split tracks cap (originalNodeFieldSuffix f 0) old (b,bell) ψ) hFields
  · have hMsg : {fields with msg := virtual.msg} = virtual :=
      NativePacketPathFields.adaptive_changeMessage prover next fixed begin Rounds a prior prior
    have hF : {F with msg := F'.msg} = F' := congrArg (fun f => originalNodeFieldSuffix f 0) hMsg
    have hGuard : ¬ originalNodeTapeGuards R.π split tracks cap F' old.1 old.2.1 old.2.2 (b,bell) := by
      rw [← hF,originalNodeTapeGuards_changeMessage R.π split tracks cap F F'.msg old (b,bell)]
      exact hg
    exact (originalNodeRefinedPhysicalDensity_zero_of_guard R.π split tracks cap F old (b,bell) ψ hg).trans
      (originalNodeRefinedPhysicalDensity_zero_of_guard R.π split tracks cap F' old (b,bell) ψ hGuard).symm

/-- One complete original node block uses the literal native Kraus
paths and retains its actual physical survivor key. Its raw indexed
continuation may be evaluated with the public selected-member fields. -/
theorem originalSelectedNodeReadout_refinements {v depth ambient lam : ℕ} {C : TargetCircuit}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x tape : Str) (start gates reports : ℕ)
    (j : Roots R) (node : CCZTreeNode depth)
    (member : Roots R → CCZPublicMembers depth) (keys : Roots R → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (prover : Prover) (prior : Transcript) (ψ : QState prover.n)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    let cap := V.msgBound x
    let begin := start+rank*Rounds
    let next (t : Transcript) := (V.next (V.view x tape t)).take cap
    let fixed := P.originalCCZSelectedNodeNext node (member j) split tracks begin gates reports cap
    prior.length = begin → R.stateAt split tracks start cap prior = some seed →
    (∀ t : Transcript, prior <+: t → ∀ h : t.length-start < R.horizon, V.next (V.view x tape t) =
      ((R.stateAt split tracks start cap t).map (R.command split tracks (t.length-start) gates reports h)).getD []) →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    ∀ read : Path prover begin Rounds → RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y,
      (∑ a : Path prover begin Rounds,
        let τ := adaptiveResourceHistory prover next begin Rounds a prior
        let Q := adaptivePathKraus prover next begin Rounds a prior
        (R.stateAt split tracks start cap τ).elim 0 (fun s =>
          if cczStateMembers first s.verifierState node = member j node then
            read a (P.liveTreePad B.keyDigits s ∘ node.retainedPacket (member j)) (Q * amplitudeDensity ψ * Qᴴ)
          else 0)) =
      ∑ a : Path prover begin Rounds,
        let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive prover fixed begin Rounds a prior) 0
        ∑ b : (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel),
          if ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i) then
            read a (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2
              (originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ)
          else 0 := by
  intro rank first P K child old ord cap begin next fixed hPrior hSeed hRoute hFrontier read
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  let Q := adaptivePathKraus prover next begin Rounds a prior
  have hDensity : Q * amplitudeDensity ψ * Qᴴ =
      amplitudeDensity ((adaptiveRecords prover next begin Rounds a prior).foldl replayRecord ψ) := by
    rw [← syndromeDecoderDensity_mulVec,adaptivePathKraus_apply,adaptivePath_eq_replay]
  rw [hDensity]
  refine (R.originalNodeRetainedReadout_eq B hJobs hRoster split tracks start cap j node member keys seed prover next prior
    hUse hSyn hBell ψ (read a) hPrior hSeed hFrontier a).trans ?_
  apply Finset.sum_congr rfl
  rintro ⟨b,bell⟩ _
  split_ifs with hSelected
  · have hCell := R.originalSelectedNodeRefinedDensity_eq B hJobs hRoster split tracks V x tape start gates reports j node
      member keys seed prover prior b bell ψ hUse hSyn hBell hPrior hSeed hRoute hFrontier hSelected a
    exact congrArg (read a (originalNodeRetainedTapeEquiv R.π split tracks b bell old).2.2.2.2.2) hCell
  · rfl

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
