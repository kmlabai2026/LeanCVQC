import Theorems.Lem_QSampVerif_ProtocolCCZTypedPlacedContext
import Theorems.Lem_QSampVerif_ProtocolCCZTypedStaticSteps
import Theorems.Lem_QSampVerif_ProtocolCCZNodeReplyContext
import Theorems.Lem_QSampVerif_CCZNativeVerifierContext

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary UnaryTupleArithmetic

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

theorem controlJob_lt_roster (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :
    cczUseControlJob (firstNodeJob before node) i g < P.roster.length := by
  let e : Distillation.GadgetEndpoint 2 := ((false,false,0),0)
  let q := cczPreparedAuxPacketEquiv (CCZNodeAuxPacket.gadget i g e)
  rw [P.roster_length,← cczUseControlJob_eq (firstNodeJob before node) depth i g e]
  change firstNodeJob before node+q.job.val < (cczGlobalJobs depth before after).length
  have h := (cczGlobalAuxJob before after node q).isLt
  rw [cczGlobalAuxJob_val] at h
  exact h

/-- The actual verifier transition for any local round of the published
fourteen-ary distillation schedule. It uses current pad state and the
original secret orders of the same selected preparation records. -/
noncomputable def roundAdvance (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v) :
    Option (NativeCCZKeyState v) :=
  let member := cczStateMembers first s.verifierState
  match cczDistillationRoundAt k with
  | .outerEncoder =>
    let chart := P.typedPacketContext (cczEncoderPacket node) (cczEncoderPacket node) hDigits
    chart.applyPatch s (some (runThreeBlockCnotKeys outerEncoderGates (chart.readKeys s)))
  | .use i stage =>
    let chart := P.typedUseContext split tracks node member i stage hDigits
    let g := cczUseControlGroup stage
    let absolute := first+(cczTreeNodeOrdinal node).val
    let cell := NativeCCZVerifierState.controlIndex absolute i g
    let decoded := s.verifierState.privateControl absolute i g
    let order := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    nativeCCZUseAdvance split tracks π s raw decoded order cell stage chart
  | .syndrome =>
    let chart := P.typedPacketContext (node.syndromePacket member) (node.decoderInputPacket member) hDigits
    chart.applyPatch s (nativeCCZAuthenticatedSyndromeKeys π (chart.readKeys s) raw)
  | .outerDecoder =>
    let chart := P.typedPacketContext (node.decoderInputPacket member) (node.decoderInputPacket member) hDigits
    chart.applyPatch s (some (runThreeBlockCnotKeys outerDecoderGates (chart.readKeys s)))
  | .decoderH j =>
    let chart := P.typedPacketContext (cczDecoderHKeyPacket node member j) (cczDecoderHRecipient node j) hDigits
    chart.applyPatch s (nativeCCZAuthenticatedHKeys π (chart.readKeys s) 0 1 (chart.readKeys s 2) raw)

end CCZGlobalPreparationLayout

private theorem nativeCCZFixedReplyInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v reads writes ambient : ℕ} {roster : List Str} (chart : NativeCCZPlacedUse v reads writes ambient roster)
      (π : Equiv.Perm (Positions v)) (raw : Str) (node base : ℕ) (orders : List Bool) (s : NativeCCZKeyState v),
      f (cczNodeReplyContext π raw roster chart.code s.verifierState node base orders) = chart.input (cczStaticReplyContext π raw) s := by
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let fs := [field 0,field 1,field 2,field 3,field 4]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hField _
  intro v reads writes ambient roster chart π raw node base orders s
  let a : Fin 8 → Str := ![unary (3*7^v),tup roster,chart.code,cczStaticReplyContext π raw,s.verifierState.code,
    unary node,unary base,tup (orders.map fun b => [b])]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  change tup [field 0 w,field 1 w,field 2 w,field 3 w,field 4 w] = _
  rw [hA,hA,hA,hA,hA]
  rfl

/-- Run every original node reply through the actual physical packet
context of the same local round, including the literal cut and gadget order. -/
theorem nativeCCZTypedNodeReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
      (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (first : ℕ)
      (π : Equiv.Perm (Positions v)) (orders : List Bool) (hDigits : ∀ d ∈ P.keys,d.length ≤ 2)
      (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v),
      s.pads.length = ambient → 42*(first+cczDistillationNodes depth) ≤ s.controls.length →
      (∀ c ∈ s.controls,c.length ≤ 2) → orders.length = P.roster.length →
      let member := cczStateMembers first s.verifierState
      let chart := P.roundPacketContext split tracks node member k
      let con := cczNodeReplyContext π raw P.roster chart s.verifierState (first+(cczTreeNodeOrdinal node).val)
        (CCZGlobalPreparationLayout.firstNodeJob before node) orders
      f (tup [unary k.val,con]) = encOpt ((P.roundAdvance split tracks node first π orders hDigits k raw s).map
        (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨encode,hEncode,he⟩ := nativeCCZStaticCliffordStep_polytime nativeOuterEncoderKeys_polytime
  obtain ⟨syndrome,hSyndrome,hq⟩ := nativeCCZStaticSyndromeStep_polytime
  obtain ⟨decode,hDecode,hd⟩ := nativeCCZStaticCliffordStep_polytime nativeOuterDecoderKeys_polytime
  obtain ⟨readH,hReadH,hh⟩ := nativeCCZStaticHadamardStep_polytime
  obtain ⟨use,hUse,hu⟩ := nativeCCZUseStageReplay_polytime split tracks
  obtain ⟨args,hArgs,ha⟩ := nativeCCZUseReplyPayloadFromNode_polytime
  obtain ⟨fixed,hFixed,hf⟩ := nativeCCZFixedReplyInput_polytime
  obtain ⟨dispatch,hDispatch,hD⟩ := nativeCCZNodeDispatcher_polytime hEncode (hUse.comp hArgs) hSyndrome hDecode
    (finishH := fun _ => readH) (fun _ => hReadH)
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  let inputs (w : Str) := tup [pair 0 w,fixed (pair 1 w),pair 1 w]
  have hInputs : PolyTimeComputable inputs := by
    apply tuple_polytime [pair 0,fixed ∘ pair 1,pair 1]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl
    · exact hPair 0
    · exact hFixed.comp (hPair 1)
    · exact hPair 1
  refine ⟨dispatch ∘ inputs,hDispatch.comp hInputs,?_⟩
  intro v depth ambient before after P node first π orders hDigits k raw s hLen hCapacity hControls hOrders member chart con
  let abs := first+(cczTreeNodeOrdinal node).val
  let base := CCZGlobalPreparationLayout.firstNodeJob before node
  let context := cczStaticReplyContext π raw
  let w := tup [unary k.val,con]
  have h0 : pair 0 w = unary k.val := hp 0 ![unary k.val,con]
  have h1 : pair 1 w = con := hp 1 ![unary k.val,con]
  have hAt {r t : ℕ} (q : NativeCCZPlacedUse v r t ambient P.roster) (hCode : chart = q.code) :
      fixed con = q.input context s := by
    have hc : con = cczNodeReplyContext π raw P.roster q.code s.verifierState abs base orders := by
      change cczNodeReplyContext π raw P.roster chart s.verifierState abs base orders = _
      rw [hCode]
    rw [hc]
    exact hf q π raw abs base orders s
  change dispatch (tup [pair 0 w,fixed (pair 1 w),pair 1 w]) = _
  rw [h0,h1,hD]
  generalize hK : cczDistillationRoundAt k = branch
  have hChart : chart = P.roundPacketContext split tracks node member k := rfl
  cases branch with
  | outerEncoder =>
    let q := P.typedPacketContext (cczEncoderPacket node) (cczEncoderPacket node) hDigits
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedPacketContext_code]
    rw [hAt q hx,he q π s raw hLen]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]
  | use i stage =>
    let q := P.typedUseContext split tracks node member i stage hDigits
    let g := cczUseControlGroup stage
    let cell := NativeCCZVerifierState.controlIndex abs i g
    let decoded := s.verifierState.privateControl abs i g
    let order := orders.getD (cczUseControlJob base i g) false
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedUseContext_code]
    have hy : con = cczNodeReplyContext π raw P.roster q.code s.verifierState abs base orders := by
      change cczNodeReplyContext π raw P.roster chart s.verifierState abs base orders = _
      rw [hx]
    have hAbs : abs+1 ≤ first+cczDistillationNodes depth := by
      have hn := (cczTreeNodeOrdinal node).isLt
      dsimp [abs]
      omega
    have hCell : cell < s.controls.length := by
      have h := NativeCCZVerifierState.controlIndex_lt (node := abs) (nodes := abs+1) (by omega) i g
      exact h.trans_le ((Nat.mul_le_mul_left 42 hAbs).trans hCapacity)
    have hOrder : cczUseControlJob base i g < orders.length := hOrders.symm ▸ P.controlJob_lt_roster node i g
    change use (args (tup [unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,stage)).val,con])) = _
    rw [hy,ha i stage q π raw s abs base orders hCell hOrder hControls,hu stage q π s raw decoded order cell hLen hCell]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]
  | syndrome =>
    let q := P.typedPacketContext (node.syndromePacket member) (node.decoderInputPacket member) hDigits
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedPacketContext_code]
    rw [hAt q hx,hq q π s raw hLen]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]
  | outerDecoder =>
    let q := P.typedPacketContext (node.decoderInputPacket member) (node.decoderInputPacket member) hDigits
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedPacketContext_code]
    rw [hAt q hx,hd q π s raw hLen]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]
  | decoderH j =>
    let q := P.typedPacketContext (cczDecoderHKeyPacket node member j) (cczDecoderHRecipient node j) hDigits
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedPacketContext_code]
    rw [hAt q hx,hh q π s raw hLen]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]

end QSampVerif.TriorthogonalCCZ
