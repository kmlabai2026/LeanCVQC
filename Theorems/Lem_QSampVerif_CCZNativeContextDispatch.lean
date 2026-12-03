import Theorems.Lem_QSampVerif_CCZNativeStaticContext
import Theorems.Lem_QSampVerif_ProtocolCCZNodeDispatch

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The canonical context at an original CCZ node's local round. The
wire and origin tables share the native evaluator's physical packet order. -/
noncomputable def roundPacketContext (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds) : Str :=
  match cczDistillationRoundAt k with
  | .outerEncoder => P.packetContext (cczEncoderPacket node) (cczEncoderPacket node)
  | .use i s => P.packetContext (node.readRole member split tracks i s) (node.updateRole member tracks i s)
  | .syndrome => P.packetContext (node.syndromePacket member) (node.decoderInputPacket member)
  | .outerDecoder => P.packetContext (node.decoderInputPacket member) (node.decoderInputPacket member)
  | .decoderH g => P.packetContext (cczDecoderHKeyPacket node member g) (cczDecoderHRecipient node g)

/-- Public fields shared by the physical commands and placed key replay
for one existing node, excluding its local within-node round. -/
noncomputable def ordinalContextRequest (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Str :=
  tup [unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,unary before.length,
    unary (3*7^v),tup (cczPublicMemberBank member),tup P.roster]

end CCZGlobalPreparationLayout

private theorem constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have h : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact h ▸ StringTransducers.rewriteBits_polytime ..

private theorem useOrdinalContext_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (s : Fin 10),
      f (tup [unary (finProdFinEquiv (i,s)).val,P.ordinalContextRequest node member]) =
        P.packetContext (node.readRole member split tracks i s) (node.updateRole member tracks i s) := by
  obtain ⟨request,hRequest,hR⟩ := cczChildRosterRequest_polytime
  let E : Fin 14 × Fin 10 ≃ Fin 140 := finProdFinEquiv
  choose step hStep hs using (fun a : Fin 140 => cczUsePlacedContext_polytime split tracks (E.symm a).1 (E.symm a).2)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let get (j : Fin 7) := field j ∘ pair 1
  have hGet (j : Fin 7) : PolyTimeComputable (get j) := (hField j).comp (hPair 1)
  let digit (a : Fin 140) (_ : Str) := unary (E.symm a).1.val
  let raw (a : Fin 140) (w : Str) := tup [get 1 w,get 2 w,digit a w,get 3 w,get 4 w,get 5 w,get 6 w]
  have hRaw (a : Fin 140) : PolyTimeComputable (raw a) := by
    apply UnaryTupleArithmetic.tuple_polytime [get 1,get 2,digit a,get 3,get 4,get 5,get 6]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hGet _ | exact constant_polytime _
  let args (a : Fin 140) (w : Str) := tup [get 0 w,request (raw a w)]
  have hArgs (a : Fin 140) : PolyTimeComputable (args a) := (hGet 0).tup2 (hRequest.comp (hRaw a))
  let table (w : Str) := tup ((List.ofFn fun a : Fin 140 => step a ∘ args a).map fun f => f w)
  have hTable : PolyTimeComputable table := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hf
    exact (hStep a).comp (hArgs a)
  refine ⟨fun w => lookup (tup [pair 0 w,table w]),hLookup.comp ((hPair 0).tup2 hTable),?_⟩
  intro v depth ambient before after P node member i s
  let a := E (i,s)
  let q := P.ordinalContextRequest node member
  let w := tup [unary a.val,q]
  let fields : Fin 7 → Str := ![unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
    unary before.length,unary (3*7^v),tup (cczPublicMemberBank member),tup P.roster]
  have hQ (j : Fin 7) : get j w = fields j :=
    (congrArg (field j) (hP 1 ![unary a.val,q])).trans (hF j fields)
  have hA : E.symm a = (i,s) := E.symm_apply_apply (i,s)
  have hRawAt : request (raw a w) = P.childRosterRequest node member i := by
    change request (tup [get 1 w,get 2 w,unary (E.symm a).1.val,get 3 w,get 4 w,get 5 w,get 6 w]) = _
    rw [hQ,hQ,hA,hQ,hQ,hQ,hQ]
    exact hR P node member i
  have hArgsAt : args a w = tup [unary (4^depth),P.childRosterRequest node member i] := by
    change tup [get 0 w,request (raw a w)] = _
    rw [hQ,hRawAt]
    rfl
  change lookup (tup [pair 0 w,table w]) = _
  rw [show pair 0 w = unary a.val from hP 0 ![unary a.val,q]]
  unfold table
  rw [List.map_ofFn,hl _ _ (by simp only [List.length_ofFn]; exact a.isLt),List.getElem_ofFn]
  change step a (args a w) = _
  rw [hArgsAt]
  have h := @hs a v depth ambient before after
  rw [hA] at h
  exact h P node member

private theorem staticOrdinalRequest_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      f (P.ordinalContextRequest node member) = tup [unary (4^depth),P.rosterRequest node member] := by
  obtain ⟨request,hRequest,hR⟩ := cczMakeRosterRequest_polytime
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let shift := StringTransducers.rewriteBits (unary cczEvaluationJobs.length) [] (fun b => [b])
  have hShift : PolyTimeComputable shift := StringTransducers.rewriteBits_polytime ..
  let base := shift ∘ field 3
  let ctx (w : Str) := tup [base w,field 4 w,field 5 w,field 6 w]
  have hCtx : PolyTimeComputable ctx := by
    apply UnaryTupleArithmetic.tuple_polytime [base,field 4,field 5,field 6]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hShift.comp (hField 3) | exact hField _
  let out (w : Str) := request (tup [field 2 w,ctx w])
  have hOut : PolyTimeComputable out := hRequest.comp ((hField 2).tup2 hCtx)
  refine ⟨fun w => tup [field 0 w,out w],(hField 0).tup2 hOut,?_⟩
  intro v depth ambient before after P node member
  let w := P.ordinalContextRequest node member
  let a : Fin 7 → Str := ![unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
    unary before.length,unary (3*7^v),tup (cczPublicMemberBank member),tup P.roster]
  have hA (j : Fin 7) : field j w = a j := hF j a
  have hBase : base w = unary (before.length+cczEvaluationJobs.length) := by
    change shift (field 3 w) = _
    rw [show field 3 w = unary before.length from hA 3]
    simp only [shift,StringTransducers.rewriteBits,List.flatMap_singleton',List.append_nil,unary]
    rw [← List.replicate_add,Nat.add_comm]
  obtain ⟨hi,he⟩ := cczPublicMemberBank_at member node
  change tup [field 0 w,request (tup [field 2 w,tup [base w,field 4 w,field 5 w,field 6 w]])] = _
  rw [hA,hA,hBase,hA,hA,hA]
  change tup [unary (4^depth),request (tup [unary (cczTreeNodeOrdinal node).val,
    tup [unary (before.length+cczEvaluationJobs.length),unary (3*7^v),tup (cczPublicMemberBank member),tup P.roster]])] = _
  rw [hR _ _ _ _ _ hi,he]
  rfl

/-- One polynomial-time public context compiler covers all 154 local
CCZ rounds at every node of the actual accepted preparation roster. -/
theorem cczRoundPlacedContextFromOrdinal_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (k : Fin cczDistillationNodeRounds),
      f (tup [unary k.val,P.ordinalContextRequest node member]) = P.roundPacketContext split tracks node member k := by
  obtain ⟨setup,hSetup,hs⟩ := staticOrdinalRequest_polytime
  obtain ⟨encode,hEncode,he⟩ := cczEncoderPlacedContext_polytime
  obtain ⟨use,hUse,hu⟩ := useOrdinalContext_polytime split tracks
  obtain ⟨syndrome,hSyndrome,hsy⟩ := cczSyndromePlacedContext_polytime
  obtain ⟨decoder,hDecoder,hd⟩ := cczDecoderPlacedContext_polytime
  choose finish hFinish hf using cczDecoderHPlacedContext_polytime
  obtain ⟨dispatch,hDispatch,h⟩ := nativeCCZNodeDispatcher_polytime hEncode hUse hSyndrome hDecoder hFinish
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let fixed := setup ∘ field 1
  have hFixed : PolyTimeComputable fixed := hSetup.comp (hField 1)
  let args (w : Str) := tup [field 0 w,fixed w,field 1 w]
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime [field 0,fixed,field 1]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl
    · exact hField 0
    · exact hFixed
    · exact hField 1
  refine ⟨dispatch ∘ args,hDispatch.comp hArgs,?_⟩
  intro v depth ambient before after P node member k
  let req := P.ordinalContextRequest node member
  let w := tup [unary k.val,req]
  have hW : field 1 w = req := hF 1 ![unary k.val,req]
  have hFix : fixed w = tup [unary (4^depth),P.rosterRequest node member] := by
    change setup (field 1 w) = _
    rw [hW]
    exact hs P node member
  change dispatch (tup [field 0 w,fixed w,field 1 w]) = _
  rw [show field 0 w = unary k.val from hF 0 ![unary k.val,req],hW,hFix,h]
  unfold CCZGlobalPreparationLayout.roundPacketContext
  cases cczDistillationRoundAt k with
  | outerEncoder => exact he P node member
  | use i s => exact hu P node member i s
  | syndrome => exact hsy P node member
  | outerDecoder => exact hd P node member
  | decoderH g => exact hf g P node member

end QSampVerif.TriorthogonalCCZ
