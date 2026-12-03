import Theorems.Lem_QSampVerif_CCZNativeGlobalLeaf
import Theorems.Lem_QSampVerif_CCZNativeUseOutputRows

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Original request for the auxiliary and retained packets of an
independently placed CCZ node. -/
noncomputable def rosterRequest (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Str :=
  tup [unary (firstNodeJob before node),unary (3*7^v),cczPublicMemberWord (member node),tup P.roster]

/-- Runtime requests for the exact child supplying the first three of
the current invocation's six inputs. The public bit says whether to
look up a retained node or a selected source leaf. -/
noncomputable def childRosterRequest (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) : Str :=
  if h : node.1.val+1 < depth then
    tup [unary 1,P.rosterRequest (node.childNode i h) member,P.rosterRequest node member]
  else
    tup [unary 0,tup [unary (cczGlobalLeafJob depth before after).val,
      unary (node.childLeaf i (by have := node.1.isLt; omega)).val,unary (3*7^v),tup P.roster],
      P.rosterRequest node member]

private noncomputable def inputChildRow (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3) : Str :=
  wireList (List.ofFn fun j : Fin (3*7^v) => P.place (node.childPacket member i r,j))

private noncomputable def inputOwnRow (node : CCZTreeNode depth) (i : Fin 14) (r : Fin 3) : Str :=
  wireList (List.ofFn fun j : Fin (3*7^v) => P.place (.inr (node,CCZNodeAuxPacket.outer r i),j))

private theorem useInput_rows (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) :
    packetRows (P.useInput node member i) =
      tup (List.ofFn (P.inputChildRow node member i)) ++ tup (List.ofFn (P.inputOwnRow node i)) := by
  let a := P.inputChildRow node member i
  let b := P.inputOwnRow node i
  have hAt (r : Fin 6) : wireList (List.ofFn (fun j : Fin (3*7^v) => P.useInput node member i (r,j))) =
      Fin.append a b r := by
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    obtain ⟨s,rfl⟩ := E.surjective r
    change wireList (List.ofFn (fun j : Fin (3*7^v) => P.place
      ((match E.symm (E s) with
        | .inl r => node.childPacket member i r
        | .inr r => .inr (node,CCZNodeAuxPacket.outer r i)),j))) = _
    rw [Equiv.symm_apply_apply]
    cases s with
    | inl r =>
      change a r = Fin.append a b (r.castAdd 3)
      rw [Fin.append_left]
    | inr r =>
      change b r = Fin.append a b (r.natAdd 3)
      rw [Fin.append_right]
  unfold packetRows
  rw [show (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j : Fin (3*7^v) => P.useInput node member i (r,j))) =
    List.ofFn (Fin.append a b) from congrArg List.ofFn (funext hAt),List.ofFn_fin_append]
  simp only [tup,List.flatMap_append]
  rfl

end CCZGlobalPreparationLayout

/-- Retrieve the six physical input rows required before one of the
14 injection invocations. The other three packets are the outer-code
input addresses owned by the current node. -/
theorem cczUseIncomingRows_polytime (i : Fin 14) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth),
      f (P.childRosterRequest node member i) = packetRows (P.useInput node member i) := by
  obtain ⟨leaf,hLeaf,hl⟩ := cczGlobalLeafRows_polytime
  obtain ⟨retained,hRetained,hr⟩ := cczRetainedRosterRows_polytime
  obtain ⟨own,hOwn,ho⟩ := cczRosterPacketRows_polytime
    (fun r : Fin 3 => CCZPacketChoice.fixed (CCZNodeAuxPacket.outer r i))
  obtain ⟨lookup,hLookup,hu⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let chooseChild (w : Str) := lookup (tup [field 0 w,tup [leaf (field 1 w),retained (field 1 w)]])
  have hChooseChild : PolyTimeComputable chooseChild :=
    hLookup.comp ((hField 0).tup2 ((hLeaf.comp (hField 1)).tup2 (hRetained.comp (hField 1))))
  refine ⟨fun w => chooseChild w ++ own (field 2 w),hChooseChild.append (hOwn.comp (hField 2)),?_⟩
  intro v depth ambient before after P node member
  let cur := P.rosterRequest node member
  let child (b : ℕ) (a : Str) : Str := tup [unary b,a,cur]
  have hAt (b : ℕ) (a : Str) (j : Fin 3) : field j (child b a) = (![unary b,a,cur] : Fin 3 → Str) j :=
    hF j ![unary b,a,cur]
  have hOwn' : own cur = tup (List.ofFn (P.inputOwnRow node i)) := by
    unfold cur CCZGlobalPreparationLayout.rosterRequest
    rw [ho (P.nodeRoster node) (member node)]
    apply congrArg tup
    apply congrArg List.ofFn
    funext r
    apply congrArg wireList
    apply congrArg List.ofFn
    funext j
    rw [P.nodeRoster_wire]
    change P.place (.inr (node,(if member node 0 0 then _ else _)),j) = _
    split <;> rfl
  rw [P.useInput_rows]
  by_cases h : node.1.val+1 < depth
  · let a := P.rosterRequest (node.childNode i h) member
    change chooseChild (P.childRosterRequest node member i) ++ own (field 2 (P.childRosterRequest node member i)) = _
    unfold CCZGlobalPreparationLayout.childRosterRequest
    rw [dif_pos h]
    change chooseChild (child 1 a) ++ own (field 2 (child 1 a)) = _
    rw [show field 2 (child 1 a) = cur from hAt 1 a 2,hOwn']
    unfold chooseChild
    rw [show field 0 (child 1 a) = unary 1 from hAt 1 a 0,show field 1 (child 1 a) = a from hAt 1 a 1,
      hu _ _ (by simp)]
    simp only [List.getElem_cons_succ,List.getElem_cons_zero]
    apply congrArg (· ++ tup (List.ofFn (P.inputOwnRow node i)))
    unfold a CCZGlobalPreparationLayout.rosterRequest
    rw [hr (P.nodeRoster (node.childNode i h)) (node.childNode i h) member P.place (P.nodeRoster_wire (node.childNode i h))]
    unfold packetRows CCZGlobalPreparationLayout.inputChildRow
    simp only [node.childPacket_node member _ _ h]
    rfl
  · have hh : node.1.val+1 = depth := by have := node.1.isLt; omega
    let leafIndex := node.childLeaf i hh
    let a := tup [unary (cczGlobalLeafJob depth before after).val,unary leafIndex.val,unary (3*7^v),tup P.roster]
    change chooseChild (P.childRosterRequest node member i) ++ own (field 2 (P.childRosterRequest node member i)) = _
    unfold CCZGlobalPreparationLayout.childRosterRequest
    rw [dif_neg h]
    change chooseChild (child 0 a) ++ own (field 2 (child 0 a)) = _
    rw [show field 2 (child 0 a) = cur from hAt 0 a 2,hOwn']
    unfold chooseChild
    rw [show field 0 (child 0 a) = unary 0 from hAt 0 a 0,show field 1 (child 0 a) = a from hAt 0 a 1,
      hu _ _ (by simp)]
    simp only [List.getElem_cons_zero]
    apply congrArg (· ++ tup (List.ofFn (P.inputOwnRow node i)))
    unfold a
    rw [hl P leafIndex]
    apply congrArg tup
    apply congrArg List.ofFn
    funext r
    change wireList (List.ofFn fun j : Fin (3*7^v) => P.place (.inl (leafIndex,r),j)) =
      wireList (List.ofFn fun j : Fin (3*7^v) => P.place (node.childPacket member i r,j))
    rw [node.childPacket_leaf member i r hh]

end QSampVerif.TriorthogonalCCZ
