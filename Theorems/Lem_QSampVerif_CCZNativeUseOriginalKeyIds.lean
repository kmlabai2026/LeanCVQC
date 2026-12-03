import Theorems.Lem_QSampVerif_CCZNativeUseKeyIds

set_option autoImplicit false
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

def cczUseOriginalKeyId (base height : ℕ) (member : Fin 14 → Fin 3 → Bool)
    (incoming : Fin 6 → CCZOriginalPacketKeyId) : CCZUsePacketChoice → CCZOriginalPacketKeyId
  | .inl w => incoming w
  | .inr p => cczUseAuxKeyId base height (p.selected member)

/-- The original-key identifiers for the exact input packets, including
already retained endpoints on the earlier child. -/
def cczUseIncomingKeyId {depth : ℕ} (before after : List PreparationTreeKind)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (w : Fin 6) : CCZOriginalPacketKeyId :=
  cczTreeOriginalKeyId before after (node.useInputPacket member i w)

theorem cczUseOriginalKeyId_global {depth : ℕ} (before after : List PreparationTreeKind)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (q : CCZUsePacketChoice) :
    cczUseOriginalKeyId (CCZGlobalPreparationLayout.firstNodeJob before node) depth (member node)
      (cczUseIncomingKeyId before after node member i) q =
      cczTreeOriginalKeyId before after (node.resolveUseAddress member i (resolveUsePacket (member node) q)) := by
  cases q <;> rfl

/-- Each row uses its original fallback key record even when its
current private pad has already been written in the live store. -/
theorem cczUseOriginalKeyIds_polytime (plan : List CCZUsePacketChoice) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ base height member (incoming : Fin 6 → CCZOriginalPacketKeyId),
      f (tup [unary base,unary (4^height),cczPublicMemberWord member,tup (List.ofFn fun w => (incoming w).code)]) =
        tup (plan.map fun q => (cczUseOriginalKeyId base height member incoming q).code) := by
  obtain ⟨generic,hGeneric,hG⟩ := cczUseKeyIds_polytime plan
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨payload,hPayload,hP⟩ := tupField_polytime (1 : Fin 2)
  choose source hSource hS using (fun j : Fin 6 => tupField_polytime j)
  choose id hId hI using (fun j : Fin plan.length => tupField_polytime j)
  let select (w : Str) := generic (tup [field 0 w,field 1 w,field 2 w])
  have hSelect : PolyTimeComputable select := hGeneric.comp <| by
    apply UnaryTupleArithmetic.tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let origin (r : Fin plan.length) : Str → Str :=
    match plan[r] with
    | .inl w => source w ∘ field 3
    | .inr _ => payload ∘ id r ∘ select
  have hOrigin (r : Fin plan.length) : PolyTimeComputable (origin r) := by
    unfold origin
    cases plan[r] with
    | inl w => exact (hSource w).comp (hField 3)
    | inr p => exact hPayload.comp ((hId r).comp hSelect)
  let answer (w : Str) := tup ((List.ofFn origin).map fun f => f w)
  have hAnswer : PolyTimeComputable answer := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hOrigin r
  refine ⟨answer,hAnswer,?_⟩
  intro base height member incoming
  let a : Fin 4 → Str := ![unary base,unary (4^height),cczPublicMemberWord member,tup (List.ofFn fun w => (incoming w).code)]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hAt : select w = tup (List.ofFn fun r : Fin plan.length => cczUseKeyId base height member plan[r]) := by
    change generic (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [show field 0 w = unary base from hA 0,show field 1 w = unary (4^height) from hA 1,
      show field 2 w = cczPublicMemberWord member from hA 2,hG]
    exact congrArg tup ((List.ofFn_getElem_eq_map plan (cczUseKeyId base height member)).symm)
  have hRow (r : Fin plan.length) : origin r w = (cczUseOriginalKeyId base height member incoming plan[r]).code := by
    unfold origin
    cases h : plan[r] with
    | inl j =>
      change source j (field 3 w) = (incoming j).code
      rw [hA]
      exact hS j (fun j => (incoming j).code)
    | inr p =>
      change payload (id r (select w)) = (cczUseAuxKeyId base height (p.selected member)).code
      rw [hAt,hI r (fun r : Fin plan.length => cczUseKeyId base height member plan[r]),h]
      exact hP ![unary 1,(cczUseAuxKeyId base height (p.selected member)).code]
  change answer w = _
  unfold answer
  rw [List.map_ofFn]
  apply congrArg tup
  exact (congrArg List.ofFn (funext hRow)).trans
    (List.ofFn_getElem_eq_map plan (fun q => (cczUseOriginalKeyId base height member incoming q).code))

/-- Original key identifiers for a bank of fresh auxiliary packets,
without a live-input table. -/
theorem cczAuxKeyIds_polytime {roles : ℕ} (plan : Fin roles → CCZPacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ base height member, f (tup [unary base,unary (4^height),cczPublicMemberWord member]) =
      tup (List.ofFn fun r => (cczUseAuxKeyId base height ((plan r).selected member)).code) := by
  obtain ⟨generic,hGeneric,hG⟩ := cczUseKeyIds_polytime (List.ofFn (Sum.inr ∘ plan))
  obtain ⟨payload,hPayload,hP⟩ := tupField_polytime (1 : Fin 2)
  choose field hField hF using (fun r : Fin roles => tupField_polytime r)
  let out (r : Fin roles) := payload ∘ field r ∘ generic
  have hOut (r : Fin roles) : PolyTimeComputable (out r) := hPayload.comp ((hField r).comp hGeneric)
  let pack (w : Str) := tup ((List.ofFn out).map fun f => f w)
  have hPack : PolyTimeComputable pack := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hOut r
  refine ⟨pack,hPack,?_⟩
  intro base height member
  let w := tup [unary base,unary (4^height),cczPublicMemberWord member]
  let fields (r : Fin roles) := tup [unary 1,(cczUseAuxKeyId base height ((plan r).selected member)).code]
  have hGenericAt : generic w = tup (List.ofFn fields) := by
    simpa only [w,List.map_ofFn,fields,Function.comp_def,cczUseKeyId] using hG base height member
  have hAt (r : Fin roles) : out r w = (cczUseAuxKeyId base height ((plan r).selected member)).code := by
    change payload (field r (generic w)) = _
    rw [hGenericAt,hF r fields]
    exact hP ![unary 1,(cczUseAuxKeyId base height ((plan r).selected member)).code]
  change pack w = _
  unfold pack
  rw [List.map_ofFn]
  exact congrArg tup (congrArg List.ofFn (funext hAt))

end QSampVerif.TriorthogonalCCZ
