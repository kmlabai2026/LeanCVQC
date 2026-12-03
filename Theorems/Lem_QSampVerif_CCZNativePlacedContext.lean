import Theorems.Lem_QSampVerif_CCZNativeIncomingKeyIds
import Theorems.Lem_QSampVerif_CCZNativeUseUpdatePlacement

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- Original replay keys in the same order as a physical wire table. -/
def cczOriginWords {depth roles : ℕ} (before after : List PreparationTreeKind)
    (atRole : Fin roles → CCZTreePacket depth) : Str :=
  tup (List.ofFn fun r => (cczTreeOriginalKeyId before after (atRole r)).code)

/-- Context for an atomic authenticated step, in the order
`[read rows, read origins, write rows, write origins]`. -/
noncomputable def CCZGlobalPreparationLayout.packetContext {v depth ambient reads writes : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth) : Str :=
  tup [packetRows (CCZTreeNode.placePackets read P.place),cczOriginWords before after read,
    packetRows (CCZTreeNode.placePackets write P.place),cczOriginWords before after write]

private theorem readRows_global_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth),
      f (tup [P.rosterRequest node member,packetRows (P.useInput node member i)]) =
        packetRows (P.useReadPlace node member split tracks i s) := by
  obtain ⟨f,hf,hF⟩ := cczUseReadRosterRows_polytime split tracks i s
  refine ⟨f,hf,?_⟩
  intro v depth ambient before after P node member
  change f (tup [tup [unary (CCZGlobalPreparationLayout.firstNodeJob before node),unary (3*7^v),
    cczPublicMemberWord (member node),tup P.roster],
    tup (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j => P.useInput node member i (r,j)))]) = _
  rw [hF (P.nodeRoster node) (member node) (P.useInput node member i)]
  unfold packetRows
  apply congrArg tup
  apply congrArg List.ofFn
  funext r
  apply congrArg wireList
  apply congrArg List.ofFn
  funext j
  exact P.useReadPlace_eq node member split tracks i s r j

private theorem readOriginWords_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    {depth : ℕ} (before after : List PreparationTreeKind) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (i : Fin 14) (s : Fin 10) :
    tup ((cczUseReadAddresses split tracks i s).map fun q => (cczTreeOriginalKeyId before after
      (node.resolveUseAddress member i (resolveUsePacket (member node) q))).code) =
    cczOriginWords before after (node.readRole member split tracks i s) := by
  let plan := cczUseReadAddresses split tracks i s
  let encode (q : CCZUsePacketChoice) := (cczTreeOriginalKeyId before after
    (node.resolveUseAddress member i (resolveUsePacket (member node) q))).code
  have hLen : plan.length = cczUseReadRoleCount s := cczUseReadAddresses_length split tracks i s
  change tup (plan.map encode) = tup (List.ofFn (fun r : Fin (cczUseReadRoleCount s) =>
    (cczTreeOriginalKeyId before after (node.readRole member split tracks i s r)).code))
  apply congrArg tup
  rw [← List.ofFn_getElem_eq_map plan encode]
  calc
    _ = List.ofFn (fun r : Fin plan.length =>
        (cczTreeOriginalKeyId before after (node.readRole member split tracks i s (Fin.cast hLen r))).code) := rfl
    _ = _ := List.ofFn_congr hLen _

/-- Compile the exact wire and fallback-key context of a native
injection cut from its original incoming-child request. -/
theorem cczUsePlacedContext_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      f (tup [unary (4^depth),P.childRosterRequest node member i]) =
        P.packetContext (node.readRole member split tracks i s) (node.updateRole member tracks i s) := by
  obtain ⟨incoming,hIncoming,hI⟩ := cczUseIncomingRows_polytime i
  obtain ⟨read,hRead,hR⟩ := readRows_global_polytime split tracks i s
  obtain ⟨write,hWrite,hW⟩ := cczGlobalUseUpdateRows_polytime tracks i s
  obtain ⟨readOrigins,hReadOrigins,hRO⟩ := cczUseOriginsFromRoster_polytime i (cczUseReadAddresses split tracks i s)
  obtain ⟨writeOrigins,hWriteOrigins,hWO⟩ := cczUseOriginsFromRoster_polytime i (cczUseUpdateChoices tracks i s)
  obtain ⟨child,hChild,hChildAt⟩ := tupField_polytime (1 : Fin 2)
  obtain ⟨parent,hParent,hParentAt⟩ := tupField_polytime (2 : Fin 3)
  let req (w : Str) := tup [parent (child w),incoming (child w)]
  have hReq : PolyTimeComputable req := (hParent.comp hChild).tup2 (hIncoming.comp hChild)
  let fs := [read ∘ req,readOrigins,write ∘ req,writeOrigins]
  refine ⟨fun w => tup (fs.map fun f => f w),?_,?_⟩
  · apply UnaryTupleArithmetic.tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hRead.comp hReq
    · exact hReadOrigins
    · exact hWrite.comp hReq
    · exact hWriteOrigins
  intro v depth ambient before after P node member
  let q := P.childRosterRequest node member i
  let w := tup [unary (4^depth),q]
  have hQ : child w = q := hChildAt ![unary (4^depth),q]
  have hParentQ : parent q = P.rosterRequest node member := by
    unfold q CCZGlobalPreparationLayout.childRosterRequest
    split <;> exact hParentAt ![_,_,P.rosterRequest node member]
  have hReqAt : req w = tup [P.rosterRequest node member,packetRows (P.useInput node member i)] := by
    change tup [parent (child w),incoming (child w)] = _
    rw [hQ,hParentQ,hI P node member]
  change tup [read (req w),readOrigins w,write (req w),writeOrigins w] = _
  rw [hReqAt,hR P node member,show write (tup [P.rosterRequest node member,packetRows (P.useInput node member i)]) = _
    from hW P node member]
  rw [show readOrigins w = _ from hRO P node member,show writeOrigins w = _ from hWO P node member]
  rw [readOriginWords_eq]
  let plan := cczUseUpdateChoices tracks i s
  let code (q : CCZUsePacketChoice) := (cczTreeOriginalKeyId before after
    (node.resolveUseAddress member i (resolveUsePacket (member node) q))).code
  have hWriteEq : tup (plan.map code) = cczOriginWords before after (node.updateRole member tracks i s) :=
    congrArg tup ((List.ofFn_getElem_eq_map plan code).symm)
  change tup [packetRows (P.useReadPlace node member split tracks i s),
    cczOriginWords before after (node.readRole member split tracks i s),
    packetRows (P.useUpdatePlace node member tracks i s),tup (plan.map code)] = _
  rw [hWriteEq]
  rfl

end QSampVerif.TriorthogonalCCZ
