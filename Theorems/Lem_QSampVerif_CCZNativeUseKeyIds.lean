import Theorems.Lem_QSampVerif_CCZNativeUseOutputRows

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The original preparation location of one physical packet, in the
coordinates used by the native preparation key replay. -/
structure CCZOriginalPacketKeyId where
  kind : PreparationTreeKind
  first : ℕ
  height : ℕ
  job : ℕ
  row : Fin kind.logicalWires

def CCZOriginalPacketKeyId.code (p : CCZOriginalPacketKeyId) : Str :=
  tup [p.kind.code,unary p.first,unary (4^p.height),unary p.job,unary p.row.val]

/-- First selected record of the specified original four-ary job,
with its checked job kind and authenticated packet row. -/
def cczUseAuxKeyId (base height : ℕ) (p : CCZNodeAuxPacket) : CCZOriginalPacketKeyId :=
  let s := cczPreparedAuxPacketEquiv p
  ⟨s.kind,0,height,base+s.job.val,s.packet⟩

/-- Original identifier of a selected source leaf, a retained child
endpoint, or another auxiliary packet in the global physical chart. -/
def cczTreeOriginalKeyId {depth : ℕ} (before after : List PreparationTreeKind) :
    CCZTreePacket depth → CCZOriginalPacketKeyId
  | .inl (leaf,r) => ⟨.ccz,leaf.val,0,(cczGlobalLeafJob depth before after).val,r⟩
  | .inr (node,p) => cczUseAuxKeyId (CCZGlobalPreparationLayout.firstNodeJob before node) depth p

theorem cczTreeOriginalKeyId_address (v depth : ℕ) (before after : List PreparationTreeKind)
    (p : CCZTreePacket depth) (j : Fin (3*7^v)) :
    let id := cczTreeOriginalKeyId before after p
    let a := cczTreePreparedAddress v depth before after (p,j)
    (cczGlobalJobs depth before after)[a.1] = id.kind ∧
    a.1.val = id.job ∧ a.2.1.val = id.first ∧ a.2.2.val = (finProdFinEquiv (id.row,j)).val := by
  rcases p with ⟨leaf,r⟩ | ⟨node,p⟩
  · exact ⟨cczGlobalLeafJob_kind depth before after,rfl,rfl,rfl⟩
  · exact ⟨cczGlobalAuxJob_kind before after node (cczPreparedAuxPacketEquiv p),rfl,rfl,rfl⟩

/-- The verifier obtains the current value of a live input from its
store, and initializes a fresh packet from the original key record. -/
def cczUseKeyId (base height : ℕ) (member : Fin 14 → Fin 3 → Bool) : CCZUsePacketChoice → Str
  | .inl w => tup [unary 0,unary w.val]
  | .inr p => tup [unary 1,(cczUseAuxKeyId base height (p.selected member)).code]

private theorem constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have h : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact h ▸ StringTransducers.rewriteBits_polytime ..

private theorem auxIdentifier_polytime (p : CCZNodeAuxPacket) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ base height member, f (tup [unary base,unary (4^height),cczPublicMemberWord member]) =
      tup [unary 1,(cczUseAuxKeyId base height p).code] := by
  let s := cczPreparedAuxPacketEquiv p
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let number (w : Str) := field 0 w ++ unary s.job.val
  have hNumber : PolyTimeComputable number := (hField 0).append (constant_polytime _)
  let fs : List (Str → Str) := [fun _ => s.kind.code,fun _ => unary 0,field 1,number,fun _ => unary s.packet.val]
  let word (w : Str) := tup (fs.map fun f => f w)
  have hWord : PolyTimeComputable word := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact constant_polytime _ | exact hField _ | exact hNumber
  refine ⟨fun w => tup [unary 1,word w],(constant_polytime _).tup2 hWord,?_⟩
  intro base height member
  let a : Fin 3 → Str := ![unary base,unary (4^height),cczPublicMemberWord member]
  let w := tup (List.ofFn a)
  change tup [unary 1,word w] = _
  have h0 : field 0 w = unary base := hF 0 a
  have h1 : field 1 w = unary (4^height) := hF 1 a
  have hN : number w = unary (base+s.job.val) := by
    unfold number
    rw [h0]
    exact (List.replicate_add _ _ _).symm
  unfold word fs
  simp only [List.map_cons,List.map_nil,h1,hN]
  rfl

private theorem packetIdentifier_polytime (p : CCZUsePacketChoice) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ base height member, f (tup [unary base,unary (4^height),cczPublicMemberWord member]) =
      cczUseKeyId base height member p := by
  rcases p with w | p
  · exact ⟨fun _ => tup [unary 0,unary w.val],constant_polytime _,by intros; rfl⟩
  obtain ⟨off,hOff,hF⟩ := auxIdentifier_polytime p.ifFalse
  obtain ⟨on,hOn,hT⟩ := auxIdentifier_polytime p.ifTrue
  obtain ⟨lookup,hLookup,hL⟩ := unaryTupleLookup_polytime
  obtain ⟨field,hField,hAt⟩ := tupField_polytime (2 : Fin 3)
  let e : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
  let choice (w : Str) := lookup (tup [unary (e p.selector).val,field w])
  have hh : PolyTimeComputable choice := hLookup.comp ((constant_polytime _).tup2 hField)
  refine ⟨fun w => lookup (tup [choice w,tup [off w,on w]]),hLookup.comp (hh.tup2 (hOff.tup2 hOn)),?_⟩
  intro base height member
  let cs (r : Fin 42) := let a := e.symm r; unary (member a.1 a.2).toNat
  let a : Fin 3 → Str := ![unary base,unary (4^height),cczPublicMemberWord member]
  let z := tup (List.ofFn a)
  have h2 : field z = tup (List.ofFn cs) := hAt a
  have hc : choice z = unary (member p.selector.1 p.selector.2).toNat := by
    change lookup (tup [unary (e p.selector).val,field z]) = _
    rw [h2,hL _ _ (by simp only [List.length_ofFn]; exact (e p.selector).isLt),List.getElem_ofFn]
    change unary (member (e.symm (e p.selector)).1 (e.symm (e p.selector)).2).toNat = _
    rw [Equiv.symm_apply_apply]
  change lookup (tup [choice z,tup [off z,on z]]) = _
  have ho : off z = tup [unary 1,(cczUseAuxKeyId base height p.ifFalse).code] := hF base height member
  have hn : on z = tup [unary 1,(cczUseAuxKeyId base height p.ifTrue).code] := hT base height member
  rw [hc,ho,hn]
  cases h : member p.selector.1 p.selector.2 with
  | false =>
    simp only [Bool.toNat_false]
    rw [hL _ _ (by simp)]
    simp only [List.getElem_cons_zero,cczUseKeyId,CCZPacketChoice.selected,h,Bool.false_eq_true,if_false]
  | true =>
    simp only [Bool.toNat_true]
    rw [hL _ _ (by simp)]
    simp only [List.getElem_cons_succ,List.getElem_cons_zero,cczUseKeyId,CCZPacketChoice.selected,h,if_true]

/-- Compile exact initial-key identifiers for a fixed addressed wire
list, with the same member selector as the physical wire compiler. -/
theorem cczUseKeyIds_polytime (plan : List CCZUsePacketChoice) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ base height member, f (tup [unary base,unary (4^height),cczPublicMemberWord member]) =
      tup (plan.map (cczUseKeyId base height member)) := by
  choose f hf hF using packetIdentifier_polytime
  let g (w : Str) := tup ((plan.map f).map fun u => u w)
  have hg : PolyTimeComputable g := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro u hu
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    exact hf p
  refine ⟨g,hg,?_⟩
  intro base height member
  simp only [g,List.map_map]
  apply congrArg tup
  apply congrArg (fun fn => plan.map fn)
  funext p
  exact hF p base height member

theorem cczUseReadKeyIds_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ base height member, f (tup [unary base,unary (4^height),cczPublicMemberWord member]) =
      tup ((cczUseReadAddresses split tracks i s).map (cczUseKeyId base height member)) :=
  cczUseKeyIds_polytime (cczUseReadAddresses split tracks i s)

theorem cczUseUpdateKeyIds_polytime (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ base height member, f (tup [unary base,unary (4^height),cczPublicMemberWord member]) =
      tup ((cczUseUpdateChoices tracks i s).map (cczUseKeyId base height member)) :=
  cczUseKeyIds_polytime (cczUseUpdateChoices tracks i s)

end QSampVerif.TriorthogonalCCZ
