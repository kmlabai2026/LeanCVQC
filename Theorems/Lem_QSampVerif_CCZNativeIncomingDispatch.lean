import Theorems.Lem_QSampVerif_CCZNativeIncomingRows
import Theorems.Lem_QSampVerif_CCZNativeChildOrdinal

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- Public member selections in the same bottom-up order as the node
clock, with the already accepted child's original selection retained. -/
def cczPublicMemberBank {depth : ℕ} (member : CCZPublicMembers depth) : List Str :=
  (cczTreeNodeOrder depth).map (cczPublicMemberWord ∘ member)

theorem cczPublicMemberBank_at {depth : ℕ} (member : CCZPublicMembers depth) (node : CCZTreeNode depth) :
    ∃ hi : (cczTreeNodeOrdinal node).val < (cczPublicMemberBank member).length,
      (cczPublicMemberBank member)[(cczTreeNodeOrdinal node).val] = cczPublicMemberWord (member node) := by
  have hi : (cczTreeNodeOrdinal node).val < (cczPublicMemberBank member).length := by
    simpa only [cczPublicMemberBank,List.length_map,cczTreeNodeOrder_length,cczDistillationNodes] using
      (cczTreeNodeOrdinal node).isLt
  refine ⟨hi,?_⟩
  simp only [cczPublicMemberBank,List.getElem_map,Function.comp_apply,cczTreeNodeOrdinal_at]

/-- Build a node request from its original auxiliary job bank and
the ordered public members already recorded for the tree. -/
theorem cczMakeRosterRequest_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first width ordinal : ℕ) (members roster : List Str) (h : ordinal < members.length),
      f (tup [unary ordinal,tup [unary first,unary width,tup members,tup roster]]) =
        tup [unary (cczNodeRosterBase first ordinal),unary width,members[ordinal],tup roster] := by
  obtain ⟨base,hBase,hb⟩ := cczNodeRosterBase_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let get (j : Fin 4) := field j ∘ outer 1
  have hGet (j : Fin 4) : PolyTimeComputable (get j) := (hField j).comp (hOuter 1)
  let b (w : Str) := base (tup [get 0 w,outer 0 w])
  let m (w : Str) := lookup (tup [outer 0 w,get 2 w])
  have hB : PolyTimeComputable b := hBase.comp ((hGet 0).tup2 (hOuter 0))
  have hM : PolyTimeComputable m := hLookup.comp ((hOuter 0).tup2 (hGet 2))
  refine ⟨fun w => tup [b w,get 1 w,m w,get 3 w],?_,?_⟩
  · apply UnaryTupleArithmetic.tuple_polytime [b,get 1,m,get 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hB | exact hGet _ | exact hM
  intro first width ordinal members roster h
  let fields : Fin 4 → Str := ![unary first,unary width,tup members,tup roster]
  let ctx := tup (List.ofFn fields)
  let w := tup [unary ordinal,ctx]
  have hW : outer 0 w = unary ordinal := hO 0 ![unary ordinal,ctx]
  have hAt (j : Fin 4) : get j w = fields j := by
    change field j (outer 1 w) = _
    rw [show outer 1 w = ctx from hO 1 ![unary ordinal,ctx]]
    exact hF j fields
  have hBase' : b w = unary (cczNodeRosterBase first ordinal) := by
    change base (tup [get 0 w,outer 0 w]) = _
    rw [show get 0 w = unary first from hAt 0,hW,hb]
  have hMember : m w = members[ordinal] := by
    change lookup (tup [outer 0 w,get 2 w]) = _
    rw [hW,show get 2 w = tup members from hAt 2,hl _ _ h]
  change tup [b w,get 1 w,m w,get 3 w] = _
  rw [hBase',hMember,show get 1 w = unary width from hAt 1,show get 3 w = tup roster from hAt 3]

/-- Compute a node's accepted input request directly from the public
ordinal and member list, with no privately chosen address inputs. -/
theorem cczChildRosterRequest_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (i : Fin 14),
      f (tup [unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,unary i.val,
        unary before.length,unary (3*7^v),tup (cczPublicMemberBank member),tup P.roster]) =
      P.childRosterRequest node member i := by
  obtain ⟨route,hRoute,hR⟩ := cczChildOrdinal_polytime
  obtain ⟨request,hRequest,hQ⟩ := cczMakeRosterRequest_polytime
  obtain ⟨lookup,hLookup,hL⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let child (w : Str) := route (tup [field 0 w,field 1 w,field 2 w])
  have hChild : PolyTimeComputable child := hRoute.comp <| by
    apply UnaryTupleArithmetic.tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let growing := StringTransducers.rewriteBits (unary cczEvaluationJobs.length) [] (fun b => [b])
  have hGrowing : PolyTimeComputable growing := StringTransducers.rewriteBits_polytime ..
  let base := growing ∘ field 3
  let j := pair 1 ∘ child
  let tag := pair 0 ∘ child
  have hj : PolyTimeComputable j := (hPair 1).comp hChild
  have hTag : PolyTimeComputable tag := (hPair 0).comp hChild
  let ctx (w : Str) := tup [base w,field 4 w,field 5 w,field 6 w]
  have hCtx : PolyTimeComputable ctx := by
    apply UnaryTupleArithmetic.tuple_polytime [base,field 4,field 5,field 6]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hGrowing.comp (hField 3) | exact hField _
  let leaf (w : Str) := tup [field 3 w,j w,field 4 w,field 6 w]
  have hLeaf : PolyTimeComputable leaf := by
    apply UnaryTupleArithmetic.tuple_polytime [field 3,j,field 4,field 6]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hj | exact hField _
  let inner (w : Str) := request (tup [j w,ctx w])
  let parent (w : Str) := request (tup [field 1 w,ctx w])
  have hInner : PolyTimeComputable inner := hRequest.comp (hj.tup2 hCtx)
  have hParent : PolyTimeComputable parent := hRequest.comp ((hField 1).tup2 hCtx)
  let chosen (w : Str) := lookup (tup [tag w,tup [leaf w,inner w]])
  have hChosen : PolyTimeComputable chosen := hLookup.comp (hTag.tup2 (hLeaf.tup2 hInner))
  refine ⟨fun w => tup [tag w,chosen w,parent w],?_,?_⟩
  · apply UnaryTupleArithmetic.tuple_polytime [tag,chosen,parent]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hTag
    · exact hChosen
    · exact hParent
  intro v depth ambient before after P node member i
  let n := cczDistillationNodes depth
  let r := (cczTreeNodeOrdinal node).val
  let members := cczPublicMemberBank member
  let wFields : Fin 7 → Str := ![unary n,unary r,unary i.val,unary before.length,unary (3*7^v),tup members,tup P.roster]
  let w := tup (List.ofFn wFields)
  have hAt (a : Fin 7) : field a w = wFields a := hF a wFields
  have hA (b o : ℕ) (he : cczChildOrdinal n r i.val = (b,o)) : child w = tup [unary b,unary o] := by
    change route (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [show field 0 w = unary n from hAt 0,show field 1 w = unary r from hAt 1,
      show field 2 w = unary i.val from hAt 2,hR,he]
  have hCtxAt : ctx w = tup [unary (before.length+cczEvaluationJobs.length),unary (3*7^v),
      tup members,tup P.roster] := by
    change tup [growing (field 3 w),field 4 w,field 5 w,field 6 w] = _
    rw [show field 3 w = unary before.length from hAt 3,show field 4 w = unary (3*7^v) from hAt 4,
      show field 5 w = tup members from hAt 5,show field 6 w = tup P.roster from hAt 6]
    simp only [growing,StringTransducers.rewriteBits,List.flatMap_singleton',List.append_nil,unary]
    rw [← List.replicate_add,Nat.add_comm]
  have hReqAt (u : CCZTreeNode depth) : request (tup [unary (cczTreeNodeOrdinal u).val,ctx w]) =
      P.rosterRequest u member := by
    obtain ⟨hu,he⟩ := cczPublicMemberBank_at member u
    rw [hCtxAt,hQ _ _ _ _ _ hu,he]
    rfl
  have hp : parent w = P.rosterRequest node member := by
    change request (tup [field 1 w,ctx w]) = _
    rw [show field 1 w = unary r from hAt 1]
    exact hReqAt node
  have hJ (b o : ℕ) (he : cczChildOrdinal n r i.val = (b,o)) : j w = unary o := by
    change pair 1 (child w) = _
    rw [hA b o he]
    exact hP 1 ![unary b,unary o]
  have hTagAt (b o : ℕ) (he : cczChildOrdinal n r i.val = (b,o)) : tag w = unary b := by
    change pair 0 (child w) = _
    rw [hA b o he]
    exact hP 0 ![unary b,unary o]
  change tup [tag w,chosen w,parent w] = _
  by_cases h : node.1.val+1 < depth
  · have e := cczChildOrdinal_node node i h
    have hInnerAt : inner w = P.rosterRequest (node.childNode i h) member := by
      change request (tup [j w,ctx w]) = _
      rw [hJ _ _ e]
      exact hReqAt _
    rw [hp,hTagAt _ _ e]
    unfold chosen CCZGlobalPreparationLayout.childRosterRequest
    rw [hTagAt _ _ e,hL _ _ (by simp),dif_pos h]
    simp only [List.getElem_cons_succ,List.getElem_cons_zero,hInnerAt]
  · have hh : node.1.val+1 = depth := by have := node.1.isLt; omega
    have e := cczChildOrdinal_leaf node i hh
    have hLeafAt : leaf w = tup [unary (cczGlobalLeafJob depth before after).val,
        unary (node.childLeaf i hh).val,unary (3*7^v),tup P.roster] := by
      change tup [field 3 w,j w,field 4 w,field 6 w] = _
      rw [show field 3 w = unary before.length from hAt 3,hJ _ _ e,
        show field 4 w = unary (3*7^v) from hAt 4,show field 6 w = tup P.roster from hAt 6]
      rfl
    rw [hp,hTagAt _ _ e]
    unfold chosen CCZGlobalPreparationLayout.childRosterRequest
    rw [hTagAt _ _ e,hL _ _ (by simp),dif_neg h]
    simp only [List.getElem_cons_zero,hLeafAt]

/-- The six actual invocation inputs from the original roster, current
node ordinal, child digit, and public choices. -/
theorem cczUseIncomingFromOrdinal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (i : Fin 14),
      f (tup [unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,unary i.val,
        unary before.length,unary (3*7^v),tup (cczPublicMemberBank member),tup P.roster]) =
      packetRows (P.useInput node member i) := by
  obtain ⟨request,hRequest,hR⟩ := cczChildRosterRequest_polytime
  choose check hCheck hc using cczUseIncomingRows_polytime
  obtain ⟨lookup,hLookup,hL⟩ := unaryTupleLookup_polytime
  obtain ⟨digit,hDigit,hD⟩ := tupField_polytime (2 : Fin 7)
  let g (i : Fin 14) := check i ∘ request
  have hg (i : Fin 14) : PolyTimeComputable (g i) := (hCheck i).comp hRequest
  let table (w : Str) := tup ((List.ofFn g).map fun q => q w)
  have hTable : PolyTimeComputable table := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact hg i
  refine ⟨fun w => lookup (tup [digit w,table w]),hLookup.comp (hDigit.tup2 hTable),?_⟩
  intro v depth ambient before after P node member i
  let a : Fin 7 → Str := ![unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,unary i.val,
    unary before.length,unary (3*7^v),tup (cczPublicMemberBank member),tup P.roster]
  let w := tup (List.ofFn a)
  change lookup (tup [digit w,table w]) = _
  have hI : digit w = unary i.val := hD a
  rw [hI]
  unfold table
  rw [List.map_ofFn,hL _ _ (by simp only [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  change check i (request w) = _
  exact (congrArg (check i) (hR P node member i)).trans (hc i P node member)

end QSampVerif.TriorthogonalCCZ
