import Theorems.Lem_QSampVerif_CCZNativeOriginalSelectedNodeCommand
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalLocalBoundary
import Theorems.Lem_QSampVerif_NativeAdaptiveCounterfactual
import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut
import Theorems.Lem_QSampVerif_NativePacketCompletePaths

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 9300
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript TrapCode CCZInjection Distillation NativeProgramEncoding

private abbrev Rounds := cczDistillationNodeRounds

/-- On every admitted original node prefix, the actual clipped verifier
send is the common fixed-member native send. The original verifier
still uses its own tape and literal raw records to establish admission. -/
theorem originalSelectedNodeNext_onPath {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x tape : Str) (start gates reports : ℕ)
    (τ : Transcript) (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (seed : NativeCCZKeyState v) (final : RegisterKeys v 42) :
    let rank := R.literalForestNodeEquiv (j,node)
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let cap := V.msgBound x
    let begin := start+rank.val*Rounds
    let raw := R.acceptedNodeClippedReplies start cap τ j node
    start+(rank.val+1)*Rounds ≤ τ.length →
    R.stateAt split tracks start cap (τ.take begin) = some seed →
    (∀ t : Transcript, τ.take begin <+: t → ∀ h : t.length-start < R.horizon, V.next (V.view x tape t) =
      ((R.stateAt split tracks start cap t).map (R.command split tracks (t.length-start) gates reports h)).getD []) →
    ∀ (_path : P.HonestCCZNodeLiteralPath node member first B.keyDigits
      (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final)
      (k : Fin Rounds),
      let t := τ.take (begin+k.val)
      (V.next (V.view x tape t)).take cap =
        P.originalCCZSelectedNodeNext node member split tracks begin gates reports cap t := by
  intro rank first P cap begin raw hLength hSeed hRoute path k t
  have hLen : t.length = begin+k.val := by
    change (τ.take (begin+k.val)).length = _
    rw [List.length_take_of_le]
    unfold begin
    rw [Nat.succ_mul] at hLength
    have hk := k.isLt
    omega
  let r : Fin R.horizon := finProdFinEquiv (rank,k)
  have hClock : t.length-start = r.val := by
    rw [hLen]
    change start+rank.val*Rounds+k.val-start = k.val+Rounds*rank.val
    rw [Nat.mul_comm Rounds rank.val]
    omega
  have hAt := R.stateAt_literalPreparedNodePath B hJobs hRoster split tracks start cap τ j node member seed final
    hLength hSeed path k.castSucc
  have hAt' : R.stateAt split tracks start cap t = some (path.state k.castSucc) := hAt
  have hPref : τ.take begin <+: t := List.take_prefix_take_left (Nat.le_add_right ..)
  have hRoute' := hRoute t hPref (hClock.symm ▸ r.isLt)
  rw [hAt',Option.map_some,Option.getD_some] at hRoute'
  have hIndex {m n : ℕ} (h : m = n) (hm : m < R.horizon) (hn : n < R.horizon) :
      R.command split tracks m gates reports hm (path.state k.castSucc) =
        R.command split tracks n gates reports hn (path.state k.castSucc) := by
    subst n
    rfl
  have hCommand := hIndex hClock (hClock.symm ▸ r.isLt) r.isLt
  have hEval := (R.literalPreparedNodeRound B hJobs hRoster split tracks j node k (raw k) (path.state k.castSucc)
    B.keyDigits).2 gates reports
  have hCommon := P.roundEval_onOriginalSelectedPath node member first B.keyDigits
    (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final path split tracks k
  have hEnc {A D : EvalCircuit} (hAD : A = D) (hA : A.N ≤ ambient) (hD : D.N ≤ ambient) :
      evalProgram ambient gates reports A hA = evalProgram ambient gates reports D hD := by
    subst D
    rfl
  have hSend : V.next (V.view x tape t) =
      evalProgram ambient gates reports (P.roundEval split tracks node member k)
        (P.roundEval_wires split tracks node member k).le :=
    hRoute'.trans (hCommand.trans (hEval.trans (hEnc hCommon _ _)))
  rw [hSend]
  have hk : t.length-begin = k.val := by omega
  unfold CCZGlobalPreparationLayout.originalCCZSelectedNodeNext
  rw [dif_pos (hk.symm ▸ k.isLt)]
  have hK : (⟨t.length-begin,hk.symm ▸ k.isLt⟩ : Fin Rounds) = k := Fin.ext hk
  exact congrArg (List.take cap) (hEnc (congrArg (P.roundEval split tracks node member) hK.symm) _ _)

/-- One admitted original 154-reply record can be evaluated by the
same fixed public sender over its entire physical Kraus expansion. -/
theorem originalSelectedNodeRecords_onPath {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x tape : Str) (start gates reports : ℕ)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (seed : NativeCCZKeyState v) (final : RegisterKeys v 42)
    (prover : Prover) (prior : Transcript) :
    let rank := R.literalForestNodeEquiv (j,node)
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let cap := V.msgBound x
    let begin := start+rank.val*Rounds
    let next (t : Transcript) := (V.next (V.view x tape t)).take cap
    let fixed := P.originalCCZSelectedNodeNext node member split tracks begin gates reports cap
    prior.length = begin → R.stateAt split tracks start cap prior = some seed →
    (∀ t : Transcript, prior <+: t → ∀ h : t.length-start < R.horizon, V.next (V.view x tape t) =
      ((R.stateAt split tracks start cap t).map (R.command split tracks (t.length-start) gates reports h)).getD []) →
    ∀ a : Path prover begin Rounds,
      let τ := adaptiveResourceHistory prover next begin Rounds a prior
      let raw := R.acceptedNodeClippedReplies start cap τ j node
      ∀ (_path : P.HonestCCZNodeLiteralPath node member first B.keyDigits
        (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final),
        adaptiveRecords prover next begin Rounds a prior = adaptiveRecords prover fixed begin Rounds a prior := by
  intro rank first P cap begin next fixed hLen hSeed hRoute a τ raw path
  have hτ : τ.length = prior.length+Rounds := adaptiveResourceHistory_length prover next begin Rounds a prior
  have hLength : start+(rank.val+1)*Rounds ≤ τ.length := by
    rw [hτ,hLen,Nat.succ_mul,Nat.add_assoc]
  have hPrior : τ.take begin = prior := by
    rw [← hLen]
    exact List.take_append_length
  apply adaptiveRecords_eq_of_prefixCommand
  intro i hi
  change next (τ.take (prior.length+i)) = fixed (τ.take (prior.length+i))
  rw [hLen]
  exact R.originalSelectedNodeNext_onPath B hJobs hRoster split tracks V x tape start gates reports τ j node member
    seed final hLength (hPrior.symm ▸ hSeed) (fun t ht => hRoute t (hPrior ▸ ht)) path ⟨i,hi⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript TrapCode CCZInjection Distillation NativeProgramEncoding

/-- The common ciphertext node fields are independent of both prior
private bytes and the revealed private preparation keys. At the same
physical carrier and clock they use exactly the same public messages
and original raw replies. -/
theorem originalCCZSelectedNodeFields_eq_of_place {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P Q : CCZGlobalPreparationLayout v depth ambient before after) (hPlace : P.place = Q.place)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start gates reports cap : ℕ)
    (prover : Prover) (a : Path prover start cczDistillationNodeRounds) (left right : Transcript)
    (hLength : left.length = right.length) :
    NativePacketPathFields.adaptive prover (P.originalCCZSelectedNodeNext node member split tracks start gates reports cap)
      start cczDistillationNodeRounds a left =
    NativePacketPathFields.adaptive prover (Q.originalCCZSelectedNodeNext node member split tracks start gates reports cap)
      start cczDistillationNodeRounds a right := by
  unfold NativePacketPathFields.adaptive
  apply congrArg _
  apply adaptiveRecords_eq_of_length _ _ _ _ _ _ _ _ hLength
  intro t u hLen
  unfold originalCCZSelectedNodeNext
  by_cases hFit : t.length-start < cczDistillationNodeRounds
  · have hRight : u.length-start < cczDistillationNodeRounds := hLen ▸ hFit
    rw [dif_pos hFit,dif_pos hRight]
    let k : Fin cczDistillationNodeRounds := ⟨t.length-start,hFit⟩
    have hRightRound : (⟨u.length-start,hRight⟩ : Fin cczDistillationNodeRounds) = k :=
      Fin.ext (congrArg (· - start) hLen.symm)
    have hEval := (P.roundEval_eq_of_place Q hPlace split tracks node member k).trans
      (congrArg (Q.roundEval split tracks node member) hRightRound.symm)
    have hCode {p q : EvalCircuit} (he : p = q) (hp : p.N ≤ ambient) (hq : q.N ≤ ambient) :
        evalProgram ambient gates reports p hp = evalProgram ambient gates reports q hq := by cases he; rfl
    exact congrArg (List.take cap) (hCode hEval _ _)
  · have hRight : ¬ u.length-start < cczDistillationNodeRounds := hLen ▸ hFit
    rw [dif_neg hFit,dif_neg hRight]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
