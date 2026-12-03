import Theorems.Lem_QSampVerif_CCZNativeIncomingDispatch
import Theorems.Lem_QSampVerif_CCZNativeUseOriginalKeyIds

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

private theorem constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have h : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact h ▸ StringTransducers.rewriteBits_polytime ..

private theorem cczLeafKeyIds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (job first width : ℕ) (roster : List Str),
      f (tup [unary job,unary first,unary width,tup roster]) =
        tup (List.ofFn fun r : Fin 3 => (CCZOriginalPacketKeyId.mk .ccz first 0 job r).code) := by
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let role (r : Fin 3) : List (Str → Str) := [fun _ => PreparationTreeKind.ccz.code,field 1,
    fun _ => unary 1,field 0,fun _ => unary r.val]
  let code (r : Fin 3) (w : Str) := tup ((role r).map fun f => f w)
  have hCode (r : Fin 3) : PolyTimeComputable (code r) := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    simp only [role,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact constant_polytime _ | exact hField _
  let output (w : Str) := tup ((List.ofFn code).map fun f => f w)
  have hOutput : PolyTimeComputable output := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hCode r
  refine ⟨output,hOutput,?_⟩
  intro job first width roster
  let fields : Fin 4 → Str := ![unary job,unary first,unary width,tup roster]
  let w := tup (List.ofFn fields)
  have h0 : field 0 w = unary job := hF 0 fields
  have h1 : field 1 w = unary first := hF 1 fields
  have hAt (r : Fin 3) : code r w = (CCZOriginalPacketKeyId.mk .ccz first 0 job r).code := by
    change tup [PreparationTreeKind.ccz.code,field 1 w,unary 1,field 0 w,unary r.val] = _
    rw [h0,h1]
    rfl
  change output w = _
  simp only [output,List.map_ofFn]
  exact congrArg tup (congrArg List.ofFn (funext hAt))

private theorem useIncomingIds_rows {depth : ℕ} (before after : List PreparationTreeKind) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (i : Fin 14) :
    tup (List.ofFn fun w => (cczUseIncomingKeyId before after node member i w).code) =
      tup (List.ofFn fun r : Fin 3 => (cczTreeOriginalKeyId before after (node.childPacket member i r)).code) ++
      tup (List.ofFn fun r : Fin 3 => (cczUseAuxKeyId (CCZGlobalPreparationLayout.firstNodeJob before node) depth
        (CCZNodeAuxPacket.outer r i)).code) := by
  let a (r : Fin 3) := (cczTreeOriginalKeyId before after (node.childPacket member i r)).code
  let b (r : Fin 3) := (cczUseAuxKeyId (CCZGlobalPreparationLayout.firstNodeJob before node) depth
    (CCZNodeAuxPacket.outer r i)).code
  have hAt (w : Fin 6) : (cczUseIncomingKeyId before after node member i w).code = Fin.append a b w := by
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    obtain ⟨s,rfl⟩ := E.surjective w
    change (cczTreeOriginalKeyId before after (match E.symm (E s) with
      | .inl r => node.childPacket member i r
      | .inr r => .inr (node,CCZNodeAuxPacket.outer r i))).code = _
    rw [Equiv.symm_apply_apply]
    cases s with
    | inl r =>
      change a r = Fin.append a b (r.castAdd 3)
      rw [Fin.append_left]
    | inr r =>
      change b r = Fin.append a b (r.natAdd 3)
      rw [Fin.append_right]
  rw [show (List.ofFn fun w : Fin 6 => (cczUseIncomingKeyId before after node member i w).code) = List.ofFn (Fin.append a b)
    from congrArg List.ofFn (funext hAt),List.ofFn_fin_append]
  simp only [tup,List.flatMap_append]
  rfl

/-- Compile the complete fallback key origins for the six actual
invocation input packets using the same child request as the wire rows. -/
theorem cczUseIncomingKeyIds_polytime (i : Fin 14) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      f (tup [unary (4^depth),P.childRosterRequest node member i]) =
        tup (List.ofFn fun w => (cczUseIncomingKeyId before after node member i w).code) := by
  obtain ⟨leaf,hLeaf,hL⟩ := cczLeafKeyIds_polytime
  obtain ⟨inner,hInner,hI⟩ := cczAuxKeyIds_polytime retainedChoice
  obtain ⟨outer,hOuter,hO⟩ := cczAuxKeyIds_polytime (fun r : Fin 3 => CCZPacketChoice.fixed (CCZNodeAuxPacket.outer r i))
  obtain ⟨lookup,hLookup,hU⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose part hPart hP using (fun j : Fin 3 => tupField_polytime j)
  choose item hItem hM using (fun j : Fin 4 => tupField_polytime j)
  let p (j : Fin 3) := part j ∘ field 1
  have hPart' (j : Fin 3) : PolyTimeComputable (p j) := (hPart j).comp (hField 1)
  let request (j : Fin 3) (w : Str) := tup [item 0 (p j w),field 0 w,item 2 (p j w)]
  have hRequest (j : Fin 3) : PolyTimeComputable (request j) := by
    apply UnaryTupleArithmetic.tuple_polytime [item 0 ∘ p j,field 0,item 2 ∘ p j]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hItem 0).comp (hPart' j)
    · exact hField 0
    · exact (hItem 2).comp (hPart' j)
  let chosen (w : Str) := lookup (tup [p 0 w,tup [leaf (p 1 w),inner (request 1 w)]])
  have hChosen : PolyTimeComputable chosen := hLookup.comp ((hPart' 0).tup2
    ((hLeaf.comp (hPart' 1)).tup2 (hInner.comp (hRequest 1))))
  refine ⟨fun w => chosen w ++ outer (request 2 w),hChosen.append (hOuter.comp (hRequest 2)),?_⟩
  intro v depth ambient before after P node member
  let parent := P.rosterRequest node member
  let setup (b : ℕ) (q : Str) := tup [unary (4^depth),tup [unary b,q,parent]]
  have ha (b : ℕ) (q : Str) : field 0 (setup b q) = unary (4^depth) := hF 0 ![unary (4^depth),tup [unary b,q,parent]]
  have hb (b : ℕ) (q : Str) (j : Fin 3) : p j (setup b q) = (![unary b,q,parent] : Fin 3 → Str) j := by
    change part j (field 1 (setup b q)) = _
    rw [show field 1 (setup b q) = tup [unary b,q,parent] from hF 1 ![unary (4^depth),tup [unary b,q,parent]]]
    exact hP j ![unary b,q,parent]
  have hReq (b : ℕ) (q : Str) (j : Fin 3) (u : CCZTreeNode depth) (h : p j (setup b q) = P.rosterRequest u member) :
      request j (setup b q) = tup [unary (CCZGlobalPreparationLayout.firstNodeJob before u),unary (4^depth),
        cczPublicMemberWord (member u)] := by
    change tup [item 0 (p j (setup b q)),field 0 (setup b q),item 2 (p j (setup b q))] = _
    rw [h,ha]
    let a : Fin 4 → Str := ![unary (CCZGlobalPreparationLayout.firstNodeJob before u),unary (3*7^v),
      cczPublicMemberWord (member u),tup P.roster]
    rw [show item 0 (P.rosterRequest u member) = a 0 from hM 0 a,
      show item 2 (P.rosterRequest u member) = a 2 from hM 2 a]
    rfl
  have hParent (b : ℕ) (q : Str) : outer (request 2 (setup b q)) =
      tup (List.ofFn fun r : Fin 3 => (cczUseAuxKeyId (CCZGlobalPreparationLayout.firstNodeJob before node) depth
        (CCZNodeAuxPacket.outer r i)).code) := by
    rw [hReq b q 2 node (hb b q 2),hO]
    apply congrArg tup
    apply congrArg List.ofFn
    funext r
    change (cczUseAuxKeyId _ depth (if member node 0 0 then _ else _)).code = _
    split <;> rfl
  rw [useIncomingIds_rows]
  by_cases hc : node.1.val+1 < depth
  · rw [show P.childRosterRequest node member i = tup [unary 1,P.rosterRequest (node.childNode i hc) member,parent] by
      unfold CCZGlobalPreparationLayout.childRosterRequest; rw [dif_pos hc]]
    let q := P.rosterRequest (node.childNode i hc) member
    change chosen (setup 1 q) ++ outer (request 2 (setup 1 q)) = _
    rw [hParent]
    unfold chosen
    rw [show p 0 (setup 1 q) = unary 1 from hb 1 q 0,hU _ _ (by simp)]
    simp only [List.getElem_cons_succ,List.getElem_cons_zero]
    rw [hReq 1 q 1 (node.childNode i hc) (hb 1 q 1),hI]
    apply congrArg (· ++ _)
    apply congrArg tup
    apply congrArg List.ofFn
    funext r
    rw [retainedChoice_selected,node.childPacket_node member i r hc]
    rfl
  · have he : node.1.val+1 = depth := by have := node.1.isLt; omega
    let q := tup [unary (cczGlobalLeafJob depth before after).val,unary (node.childLeaf i he).val,
      unary (3*7^v),tup P.roster]
    rw [show P.childRosterRequest node member i = tup [unary 0,q,parent] by
      unfold CCZGlobalPreparationLayout.childRosterRequest; rw [dif_neg hc]]
    change chosen (setup 0 q) ++ outer (request 2 (setup 0 q)) = _
    rw [hParent]
    unfold chosen
    rw [show p 0 (setup 0 q) = unary 0 from hb 0 q 0,show p 1 (setup 0 q) = q from hb 0 q 1,hU _ _ (by simp)]
    simp only [List.getElem_cons_zero]
    unfold q
    rw [hL]
    apply congrArg (· ++ _)
    apply congrArg tup
    apply congrArg List.ofFn
    funext r
    rw [node.childPacket_leaf member i r he]
    rfl

/-- Complete original key identifiers for a fixed measurement, prelude,
or update role list, from the same request used to recover its wire rows. -/
theorem cczUseOriginsFromRoster_polytime (i : Fin 14) (plan : List CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      f (tup [unary (4^depth),P.childRosterRequest node member i]) =
        tup (plan.map fun q => (cczTreeOriginalKeyId before after
          (node.resolveUseAddress member i (resolveUsePacket (member node) q))).code) := by
  obtain ⟨incoming,hIncoming,hi⟩ := cczUseIncomingKeyIds_polytime i
  obtain ⟨compile,hCompile,hc⟩ := cczUseOriginalKeyIds_polytime plan
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨parent,hParent,hp⟩ := tupField_polytime (2 : Fin 3)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let get (j : Fin 4) := field j ∘ parent ∘ outer 1
  have hGet (j : Fin 4) : PolyTimeComputable (get j) := (hField j).comp (hParent.comp (hOuter 1))
  let words := [get 0,outer 0,get 2,incoming]
  let args (w : Str) := tup (words.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hGet 0
    · exact hOuter 0
    · exact hGet 2
    · exact hIncoming
  refine ⟨compile ∘ args,hCompile.comp hArgs,?_⟩
  intro v depth ambient before after P node member
  let req := P.childRosterRequest node member i
  let w := tup [unary (4^depth),req]
  have hParent' : parent (outer 1 w) = P.rosterRequest node member := by
    rw [show outer 1 w = req from hO 1 ![unary (4^depth),req]]
    unfold req CCZGlobalPreparationLayout.childRosterRequest
    split <;> exact hp ![_,_,P.rosterRequest node member]
  let a : Fin 4 → Str := ![unary (CCZGlobalPreparationLayout.firstNodeJob before node),unary (3*7^v),
    cczPublicMemberWord (member node),tup P.roster]
  have h (j : Fin 4) : get j w = a j := by
    change field j (parent (outer 1 w)) = _
    rw [hParent']
    exact hF j a
  change compile (tup [get 0 w,outer 0 w,get 2 w,incoming w]) = _
  rw [show get 0 w = unary (CCZGlobalPreparationLayout.firstNodeJob before node) from h 0,
    show outer 0 w = unary (4^depth) from hO 0 ![unary (4^depth),req],
    show get 2 w = cczPublicMemberWord (member node) from h 2,
    show incoming w = _ from hi P node member,hc]
  simp only [cczUseOriginalKeyId_global]

end QSampVerif.TriorthogonalCCZ
