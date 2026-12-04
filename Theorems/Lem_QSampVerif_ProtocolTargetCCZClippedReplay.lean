import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestPhysical
import Theorems.Lem_QSampVerif_ProtocolCCZUseStageReplay
import Theorems.Lem_QSampVerif_ProtocolTargetPadAcceptance
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedCut
import Theorems.Lem_QSampVerif_ProtocolTargetCCZMemberPersistence

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation RealCompilerLayout
open NativeEvalProgram NativeProgramEncoding

/-- Read the exact packet prefix of each actual clipped reply in the
original CCZ bank order. -/
def targetCCZClippedBankReports (v : ℕ) (reply : Fin 10 → Str) :
    CCZGlobalPreparationLayout.UseBankReports v :=
  fun s => nativeRawPacketEquiv v (cczUseReadWord s).length (fun j => (reply s).getD j.val false)

private theorem nativeCCZUseFeedbackPackets_eq_readWord (s : Fin 10) :
    nativeCCZUseFeedbackPackets s = (cczUseReadWord s).length := by
  fin_cases s <;> rfl

/-- Padding a lifted arbitrary report for analytic replay leaves its
entire strict decoder prefix equal to the literal original prefix. -/
theorem targetCCZClippedBankReports_prefix (v reports : ℕ) (reply : Fin 10 → Str)
    (s : Fin 10) (hFit : (cczUseReadWord s).length*(3*7^v) ≤ (reply s).length)
    (hCount : (cczUseReadWord s).length*(3*7^v) ≤ reports) :
    let n := nativeCCZUseFeedbackPackets s*(3*7^v)
    let raw := targetCCZClippedBankReports v reply s
    let padded := List.ofFn (paddedOutcome hCount ((nativeRawPacketEquiv v _).symm raw))
    (reply s).take n = padded.take n := by
  intro n raw padded
  let count := (cczUseReadWord s).length
  let bits (j : Fin (count*(3*7^v))) := (reply s).getD j.val false
  have hRaw : raw = nativeRawPacketEquiv v count bits := rfl
  have hn : n = count*(3*7^v) := by unfold n count; rw [nativeCCZUseFeedbackPackets_eq_readWord]
  have he : padded = List.ofFn (paddedOutcome hCount bits) := by
    unfold padded
    rw [hRaw,Equiv.symm_apply_apply]
  rw [he,hn]
  apply List.ext_getElem
  · rw [List.length_take,List.length_take,List.length_ofFn,
      Nat.min_eq_left (show count*(3*7^v) ≤ (reply s).length from hFit),
      Nat.min_eq_left (show count*(3*7^v) ≤ reports from hCount)]
  · intro i hi hj
    have hi' : i < count*(3*7^v) := by
      rw [List.length_take,Nat.min_eq_left hFit] at hi
      exact hi
    rw [List.getElem_take,List.getElem_take,List.getElem_ofFn]
    change (reply s)[i]'(hi'.trans_le hFit) = if h : i < count*(3*7^v) then bits ⟨i,h⟩ else false
    rw [dif_pos hi']
    exact (List.getD_eq_getElem _ _ (hi'.trans_le hFit)).symm

/-- The actual arbitrary clipped CCZ word selector and its original
bank chart give identical strict Bell and direct report records. -/
theorem targetCCZClippedBankReports_decode (v cap : ℕ) (width : Fin 10 → ℕ) (raw : ∀ s, Qubits (width s)) :
    useBankRawRecord (targetCCZClippedBankReports v (fun s => (List.ofFn (raw s)).take cap)) =
      targetCCZNativeRawTape v cap width raw := by
  apply (nativeUseRawGroupEquiv v).injective
  funext g
  have hGroup (s : Fin 10) : nativeUseLayerGroup s = nativeUseGroupEquiv s :=
    congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt s.isLt))
  have hSurj : Function.Surjective (fun s : Fin 10 => nativeUseLayerGroup s) := by
    intro g
    exact ⟨nativeUseGroupEquiv.symm g,(hGroup _).trans (nativeUseGroupEquiv.apply_symm_apply _)⟩
  obtain ⟨s,rfl⟩ := hSurj g
  rw [targetCCZNativeRawTape_group]
  fin_cases s <;> rfl

/-- Arbitrary complete CCZ replies that agree on the actual strict
decoder inputs induce the same original typed updates and member
choices as the corresponding padded analytic record. -/
theorem targetCCZReplay_onClippedReports {v base height ambient gates reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates)
    (tr : List (Str × Str)) (start cap : ℕ) :
    let canonical (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let actual (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take cap)
    (∀ s : Fin 10, (actual s).take (nativeCCZUseFeedbackPackets s*(3*7^v)) =
      (canonical s).take (nativeCCZUseFeedbackPackets s*(3*7^v))) →
    let chosen := fun g => xor (useDecodedBit decoded.2.2 g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks chosen keys
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
      (useBankRawRecord raw) = some decoded →
    ∃ states : Fin 11 → NativeCCZKeyState v,
      (∀ j : Fin 11, (List.range j.val).foldl (fun state r =>
        state.bind (targetCCZNativeAdvance G fallback split tracks π order r (actual r)))
        (some (targetCCZInitialKeyState G.incomingPlace keys)) = some (states j)) ∧
      let final := states (Fin.last 10)
      let member := final.verifierState.member 0 0
      member = chosen ∧
      final.live (targetCCZSurvivorPlacement G member) (fun r => targetCCZUseKeyOrigin R fallback member
        (targetCCZSurvivorChoice r)) = nativeUseBoundaryWorkingKeys split tracks π original decoded 10 := by
  intro canonical actual hPrefix chosen original hDecode
  obtain ⟨states,hStates,hMember,hKeys,_⟩ := targetCCZHonestReplay_runOnBank G fallback split tracks π order keys
    raw hCount hGates decoded hDecode
  let padded (r : ℕ) := if h : r < 10 then canonical ⟨r,h⟩ else []
  let initial := some (targetCCZInitialKeyState G.incomingPlace keys)
  have hAt (r : ℕ) (hr : r < 10) (state : NativeCCZKeyState v) :
      targetCCZNativeAdvance G fallback split tracks π order r (actual r) state =
        targetCCZNativeAdvance G fallback split tracks π order r (padded r) state := by
    simp only [padded,targetCCZNativeAdvance,dif_pos hr]
    exact nativeCCZUseAdvance_prefix_congr _ _ _ _ _ _ _ _ _ _ _ (hPrefix ⟨r,hr⟩)
  have hFold (js : List ℕ) (hJs : ∀ r ∈ js, r < 10) (state : Option (NativeCCZKeyState v)) :
      js.foldl (fun s r => s.bind (targetCCZNativeAdvance G fallback split tracks π order r (actual r))) state =
      js.foldl (fun s r => s.bind (targetCCZNativeAdvance G fallback split tracks π order r (padded r))) state := by
    induction js generalizing state with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons,List.foldl_cons,ih (fun k hk => hJs k (List.mem_cons_of_mem _ hk))]
      cases state with
      | none => rfl
      | some s =>
        simp only [Option.bind_some]
        rw [hAt r (hJs r List.mem_cons_self)]
  refine ⟨states,?_ ,hMember,hKeys⟩
  intro j
  exact (hFold (List.range j.val) (fun r hr => (List.mem_range.mp hr).trans_le (Nat.lt_succ_iff.mp j.isLt))
    initial).trans (hStates j)

/-- On a fixed strict refinement of the actual arbitrary replies, each
original CCZ sender emits the physical circuit for precisely the decoded
member choices used at that cut. The rest of the reply remains recorded. -/
theorem targetCCZSend_clipped_onTypedView {context prepare command bounds send : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec context prepare command bounds send)
    {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6) (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (stage : Fin 10) (live retained complete : Str)
    (hGateWidth : 16*(3*7^v) ≤ gates) (hReplyWidth : 16*(3*7^v) ≤ reports) (decoded : UseDecodedRecord) :
    let x := commonInput lam C
    let start := prefixStart+targetReadGateStart lam C i.val
    let cut := start+stage.val
    start+10 ≤ tr.length →
    let rows := tup (List.ofFn incoming)
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let replay := targetCCZReplayRequestContext header rows (tup (List.ofFn fun g => (fallback g).code))
      (unary (7^v)) (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    let view := V.view x tape (tr.take cut)
    prepare (tup [context view,unary i.val,retained,live]) =
      encOpt (some (tup [view,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    let actual (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
    (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (actual s).length) →
    let chosen := fun g => xor (useDecodedBit decoded.2.2 g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks chosen keys
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
      (useBankRawRecord (targetCCZClippedBankReports v (fun s => actual s))) = some decoded →
    let place := targetCCZReadPlacement split tracks chosen stage G.place
    let E := packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage) place
    send (tup [TargetReadRound.callbackInput (.ccz i.val stage) (tup [view,live]),retained]) =
      evalProgram ambient gates reports E le_rfl := by
  intro x start cut hFit rows header replay view hPrepare hBounds actual hWidth chosen original hDecode place E
  let hCount (s : Fin 10) := ((Nat.mul_le_mul_right (3*7^v) (cczUseReadWord_bound s)).trans hReplyWidth)
  let hGates (s : Fin 10) := ((Nat.mul_le_mul_right (3*7^v) (cczUseReadGateWord_bound s)).trans hGateWidth)
  let raw := targetCCZClippedBankReports v (fun s => actual s)
  obtain ⟨states,hAt,hMember,_⟩ := targetCCZReplay_onClippedReports G fallback split tracks π order keys raw decoded
    hCount hGates tr start (V.msgBound x) (fun s => targetCCZClippedBankReports_prefix v reports
      (fun s => actual s) s (hWidth s) (hCount s)) hDecode
  let advance := targetCCZNativeAdvance G fallback split tracks π order
  let seed := some (targetCCZInitialKeyState G.incomingPlace keys)
  let past := tr.take cut
  let pastReply (r : ℕ) := ((((past[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
  have hPast := (targetNativeReplay_take advance seed start stage.val (V.msgBound x) cut tr le_rfl).trans
    (hAt stage.castSucc)
  have hCountPast : min (past.length-start) stage.val = stage.val := by
    change min ((tr.take cut).length-start) stage.val = stage.val
    rw [List.length_take,Nat.min_eq_left (show cut ≤ tr.length by dsimp only [cut]; have := stage.isLt; omega)]
    change min (start+stage.val-start) stage.val = stage.val
    rw [Nat.add_sub_cancel_left,Nat.min_self]
  have hPlace : targetCCZReadPlacement split tracks ((states stage.castSucc).verifierState.member 0 0) stage G.place = place := by
    apply targetCCZReadPlacement_agrees
    intro g hg
    exact (targetCCZNativeCompleted_member_agrees G fallback split tracks π order (targetCCZInitialKeyState G.incomingPlace keys)
      actual stage.val 10 g hg stage.isLt.le _ _ (hAt stage.castSucc) (hAt (Fin.last 10))).trans (congrFun hMember g)
  have hNative := hCommand R incoming G fallback π order keys hIncoming V lam C tape past prefixStart gates reports
    i stage hGateWidth hReplyWidth
  change command (tup [view,unary i.val,unary stage.val,unary ambient,unary gates,unary reports,unary (3*7^v),rows,replay,unary prefixStart]) =
    (((List.range (min (past.length-start) stage.val)).foldl (fun s r => s.bind (advance r (pastReply r))) seed).map fun st =>
      evalProgram ambient gates reports (packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage)
        (targetCCZReadPlacement split tracks (st.verifierState.member 0 0) stage G.place)) le_rfl).getD [] at hNative
  rw [hCountPast,hPast] at hNative
  let log := tup (past.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hSent := hSend.1 view retained i.val stage.val live (3*7^v) prefixStart ambient gates reports rows replay
    complete x tape log hPrepare rfl hBounds
  refine hSent.trans (hNative.trans ?_)
  simp only [Option.map_some,Option.getD_some]
  rw [hPlace]

end QSampVerif
