import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeClipping
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReverse
import Theorems.Lem_QSampVerif_CCZNativeOriginalRawRender

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9300
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

private abbrev Rounds := cczDistillationNodeRounds

private theorem take_eq_of_report_prefix {n : ℕ} {a b : Str} (ha : n ≤ a.length) (hb : n ≤ b.length)
    (h : (fun j : Fin n => a.getD j.val false) = fun j => b.getD j.val false) : a.take n = b.take n := by
  apply List.ext_getElem
  · rw [List.length_take,List.length_take,Nat.min_eq_left ha,Nat.min_eq_left hb]
  · intro j hja hjb
    have hj : j < n := Nat.lt_of_lt_of_le hja (by rw [List.length_take]; exact Nat.min_le_left _ _)
    rw [List.getElem_take,List.getElem_take,← List.getD_eq_getElem _ _ (hj.trans_le ha),
      ← List.getD_eq_getElem _ _ (hj.trans_le hb)]
    exact congrFun h ⟨j,hj⟩

private theorem prefix_of_paddedReport {n reports : ℕ} (hReport : n ≤ reports) (a : Str) (ha : n ≤ a.length)
    (b : Qubits n) (h : (fun j : Fin n => a.getD j.val false) = b) :
    a.take n = (List.ofFn (paddedOutcome hReport b)).take n := by
  apply take_eq_of_report_prefix ha (by simpa only [List.length_ofFn] using hReport)
  exact h.trans (originalPaddedReply_prefix hReport b).symm

/-- The strict typed node and its actual clipped original reply have exactly
the same authenticated prefix in each of the 154 rounds. -/
theorem originalNodeClippedRecord_prefix {v reports : ℕ} (actual : Fin Rounds → Str)
    (hWidth : ∀ k, cczDistillationVerifiedWidth v k ≤ (actual k).length)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let r := originalNodeClippedRecord v actual
    ∀ k, (actual k).take (cczDistillationVerifiedWidth v k) =
      (List.ofFn (originalNodePaddedReply r.1 r.2.1 r.2.2 hUse hSyndrome hBell k)).take (cczDistillationVerifiedWidth v k) := by
  intro r k
  by_cases h0 : k.val = 0
  · have hk : k = ⟨0,by decide⟩ := Fin.ext h0
    rw [hk,cczDistillationVerifiedWidth,cczDistillationRoundAt_encoder]
    rfl
  by_cases hWindow : k.val < 141
  · let q : Fin (14*10) := ⟨k.val-1,by omega⟩
    let p := (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin (14*10)).symm q
    have hp : (finProdFinEquiv p).val = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
    have hk : k = useNodeRound p.1 p.2 := by
      apply Fin.ext
      change k.val = 1+(finProdFinEquiv (p.1,p.2)).val
      rw [show (p.1,p.2) = p from Prod.eta p,hp]
      change k.val = 1+(k.val-1)
      omega
    rw [hk]
    have hRound : cczDistillationRoundAt (useNodeRound p.1 p.2) = .use p.1 p.2 :=
      cczDistillationRoundAt_use p.1 p.2
    have hLen := hWidth (useNodeRound p.1 p.2)
    rw [cczDistillationVerifiedWidth,hRound] at hLen ⊢
    dsimp only at hLen ⊢
    have hPackets : nativeCCZUseFeedbackPackets p.2 = (cczUseReadWord p.2).length := by
      let s := p.2
      change nativeCCZUseFeedbackPackets s = (cczUseReadWord s).length
      clear_value s
      fin_cases s <;> rfl
    rw [hPackets] at hLen
    rw [originalNodePaddedReply_use]
    exact targetCCZClippedBankReports_prefix v reports (fun s => actual (useNodeRound p.1 s)) p.2 hLen (hUse p.2)
  by_cases hSyn : k.val = 141
  · have hk : k = ⟨141,by decide⟩ := Fin.ext hSyn
    rw [hk,cczDistillationVerifiedWidth,cczDistillationRoundAt_syndrome,originalNodePaddedReply_syndrome]
    have hLen := hWidth ⟨141,by decide⟩
    rw [cczDistillationVerifiedWidth,cczDistillationRoundAt_syndrome] at hLen
    apply prefix_of_paddedReport hSyndrome _ hLen
    exact ((nativeSyndromeRawEquiv v).symm_apply_apply _).symm
  by_cases hDec : k.val = 142
  · have hk : k = ⟨142,by decide⟩ := Fin.ext hDec
    rw [hk,cczDistillationVerifiedWidth,cczDistillationRoundAt_decoder]
    rfl
  have hBound : k.val < 154 := k.isLt
  let g : Fin 11 := ⟨k.val-143,by omega⟩
  have hk : k = originalDecoderReadRound g := by
    apply Fin.ext
    change k.val = 143+(k.val-143)
    omega
  have hRound : cczDistillationRoundAt (originalDecoderReadRound g) = .decoderH g := cczDistillationRoundAt_hadamard g
  rw [hk,cczDistillationVerifiedWidth,hRound,originalNodePaddedReply_decoderH]
  have hLen := hWidth (originalDecoderReadRound g)
  rw [cczDistillationVerifiedWidth,hRound] at hLen
  apply prefix_of_paddedReport hBell _ hLen
  exact ((nativeSingleBellRawEquiv v).symm_apply_apply _).symm

/-- A strict set of clipped node reports determines the actual controller path on the complete replies. -/
theorem originalStrictNode_keyPath_onClipped {v depth ambient reports nodes : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes) (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (child : Fin 14 → RegisterKeys v 3) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hChild : ∀ i r, P.liveTreePad digits seed (node.childPacket member i r) = child i r)
    (hFresh : ∀ p, P.liveTreePad digits seed (.inr (node,p)) = P.originalPacketPad (.inr (node,p)) digits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = member u)
    (actual : Fin Rounds → Str) (hWidth : ∀ k, cczDistillationVerifiedWidth v k ≤ (actual k).length)
    (final : RegisterKeys v 42) (scalar : ℂ) :
    let order (i : Fin 14) (g : Fin 3) := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
    let raw := originalNodeClippedRecord v actual
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child raw final scalar decoded) →
    Nonempty (P.HonestCCZNodeLiteralPath node member first digits (P.roundAdvance split tracks node first π orders digits)
      actual seed final) := by
  intro order K raw decoded hData
  obtain ⟨run⟩ := P.originalStrictNode_keyPath node member first hNode digits split tracks π orders order (fun _ _ => rfl)
    hUse hSyndrome hBell child seed hValid hChild hFresh hCells hEarlier raw final scalar hData
  have hPrefix := originalNodeClippedRecord_prefix actual hWidth hUse hSyndrome hBell
  have hSteps := P.nodeTrajectory_prefix_congr split tracks node first π orders digits actual
    (fun k => List.ofFn (originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k)) run.state hPrefix run.step
  exact ⟨⟨run.state,run.start_eq,hSteps,run.known,run.inputs,run.static,run.finishMember,run.retained,run.away,run.control⟩⟩

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
