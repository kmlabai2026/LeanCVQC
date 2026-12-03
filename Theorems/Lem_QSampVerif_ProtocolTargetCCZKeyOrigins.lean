import Theorems.Lem_QSampVerif_ProtocolTargetCCZReadPackets
import Theorems.Lem_QSampVerif_ProtocolNativeCurrentPacketKeys
import Theorems.Lem_QSampVerif_ProtocolCCZVerifierState

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1750000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- Each CCZ auxiliary's fallback is its original accepted preparation
record. The terminal CNOT-aware key decoder reads this same job and row. -/
def TargetCCZAuxiliaryBank.keyOrigin {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (p : TargetCCZAuxPacket) : NativeRosterKeyOrigin v roster where
  kind := p.kind
  bank := (tup (R.wires p),R.rootDigits p) :: R.tail p
  first := 0
  height := height
  job := ⟨base+p.jobOffset,R.jobFits p⟩
  row := p.row
  jobRecord := R.original p
  fits := by simpa only [Nat.zero_add] using R.bankFits p
  rows := R.rowFits p
  digits := R.digitFits p


/-- A read or patch role has the original packet provenance of exactly
that physical address. An incoming role may use a supplied fallback
because its current pad is seeded in the store. -/
def targetCCZUseKeyOrigin {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (incoming : Fin 6 → NativeRosterKeyOrigin v roster)
    (member : Fin 3 → Bool) (role : CCZUsePacketChoice) : NativeRosterKeyOrigin v roster :=
  match role with
  | .inl r => incoming r
  | .inr r => R.keyOrigin (TargetCCZAuxPacket.fromUseAddress (r.selected (fun _ => member)))

private theorem constantOriginField_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

private theorem targetCCZOriginAt_polytime (p : TargetCCZAuxPacket) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster),
        f (tup [unary base,unary (4^height)]) = (R.keyOrigin p).code := by
  obtain ⟨offset,hOffset,ho⟩ := add (argument (0 : Fin 1)) (constant p.jobOffset)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let job := offset ∘ selfDelim ∘ pair 0
  have hJob : PolyTimeComputable job := hOffset.comp (StringTransducers.selfDelim_polytime.comp (hPair 0))
  let fs := [(fun _ : Str => p.kind.code),(fun _ => unary 0),pair 1,job,(fun _ => unary p.row.val)]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPair _ | exact hJob | exact constantOriginField_polytime _
  intro v base height roster R
  let w := tup [unary base,unary (4^height)]
  have hJob' : job w = unary (base+p.jobOffset) := by
    change offset (selfDelim (pair 0 w)) = _
    rw [show pair 0 w = unary base from hP 0 ![unary base,unary (4^height)]]
    simpa only [UnaryTupleArithmetic.input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Matrix.cons_val_zero] using ho ![base]
  change tup [p.kind.code,unary 0,pair 1 w,job w,unary p.row.val] = _
  rw [show pair 1 w = unary (4^height) from hP 1 ![unary base,unary (4^height)],hJob']
  rfl

private theorem targetCCZUseOriginAt_polytime (p : CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (incoming : Fin 6 → NativeRosterKeyOrigin v roster) (member : Fin 3 → Bool),
        f (tup [tup [unary base,unary (4^height)],tup (List.ofFn fun g => unary (member g).toNat),
          tup (List.ofFn fun r => (incoming r).code)]) = (targetCCZUseKeyOrigin R incoming member p).code := by
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  cases p with
  | inl r =>
    obtain ⟨get,hGet,hg⟩ := tupField_polytime r
    refine ⟨get ∘ field 2,hGet.comp (hField 2),?_⟩
    intro v base height roster R incoming member
    let c : Fin 6 → Str := fun i => (incoming i).code
    let a : Fin 3 → Str := ![tup [unary base,unary (4^height)],tup (List.ofFn fun g => unary (member g).toNat),
      tup (List.ofFn c)]
    change get (field 2 (tup (List.ofFn a))) = c r
    rw [hF 2 a]
    exact hg c
  | inr q =>
    let slot (b : Bool) := TargetCCZAuxPacket.fromUseAddress (if b then q.ifTrue else q.ifFalse)
    choose code hCode hC using (fun b => targetCCZOriginAt_polytime (slot b))
    obtain ⟨bit,hBit,hb⟩ := tupField_polytime q.selector.2
    obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
    let chooseBit := bit ∘ field 1
    let codes (w : Str) := tup [code false (field 0 w),code true (field 0 w)]
    refine ⟨fun w => lookup (tup [chooseBit w,codes w]),hLookup.comp
      ((hBit.comp (hField 1)).tup2 (((hCode false).comp (hField 0)).tup2 ((hCode true).comp (hField 0)))),?_⟩
    intro v base height roster R incoming member
    let hdr := tup [unary base,unary (4^height)]
    let bits (g : Fin 3) := unary (member g).toNat
    let a : Fin 3 → Str := ![hdr,tup (List.ofFn bits),tup (List.ofFn fun r => (incoming r).code)]
    let w := tup (List.ofFn a)
    have hHead : field 0 w = hdr := hF 0 a
    have hChosen : chooseBit w = unary (member q.selector.2).toNat :=
      (congrArg bit (hF 1 a)).trans (hb bits)
    have hCode' (b : Bool) : code b hdr = (R.keyOrigin (slot b)).code := hC b R
    change lookup (tup [chooseBit w,tup [code false (field 0 w),code true (field 0 w)]]) = _
    rw [hChosen,hHead,hCode',hCode']
    change lookup (tup [unary (member q.selector.2).toNat,
      tup [(R.keyOrigin (slot false)).code,(R.keyOrigin (slot true)).code]]) =
      (R.keyOrigin (slot (member q.selector.2))).code
    cases member q.selector.2 with
    | false =>
      change lookup (tup [unary 0,tup [(R.keyOrigin (slot false)).code,(R.keyOrigin (slot true)).code]]) = _
      rw [hl _ 0 (by simp)]
      rfl
    | true =>
      change lookup (tup [unary 1,tup [(R.keyOrigin (slot false)).code,(R.keyOrigin (slot true)).code]]) = _
      rw [hl _ 1 (by simp)]
      rfl

/-- Serialize original key provenance in the actual target injection
role order. The same compiler handles read, write, and survivor roles. -/
theorem targetCCZUseKeyOrigins_polytime {roles : ℕ} (plan : Fin roles → CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (incoming : Fin 6 → NativeRosterKeyOrigin v roster) (member : Fin 3 → Bool),
        f (tup [tup [unary base,unary (4^height)],tup (List.ofFn fun g => unary (member g).toNat),
          tup (List.ofFn fun r => (incoming r).code)]) =
          tup (List.ofFn fun r => (targetCCZUseKeyOrigin R incoming member (plan r)).code) := by
  choose get hGet hg using (fun r => targetCCZUseOriginAt_polytime (plan r))
  refine ⟨fun w => tup ((List.ofFn get).map fun f => f w),tuple_polytime (List.ofFn get) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hGet r
  intro v base height roster R incoming member
  simp only [List.map_ofFn,Function.comp_def,fun r => hg r R incoming member]

/-- The target invocation reads exactly the three masked member choices
of its one active use coordinate from the native chronological state. -/
theorem targetCCZCurrentMembers_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (state : NativeCCZVerifierState), 42 ≤ state.controls.length →
      (∀ entry ∈ state.controls, entry.length ≤ 2) →
      f state.code = tup (List.ofFn fun g : Fin 3 => unary (state.member 0 0 g).toNat) := by
  obtain ⟨members,hMembers,hm⟩ := nativeCCZNodeMembers_polytime
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  let node (w : Str) := members (tup [unary 0,w])
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  have hNode : PolyTimeComputable node := hMembers.comp ((constantOriginField_polytime _).tup2 hIdentity)
  let args (w : Str) := tup [tup [node w,unary 0],unary 3]
  have hArgs : PolyTimeComputable args :=
    (hNode.tup2 (constantOriginField_polytime _)).tup2 (constantOriginField_polytime _)
  refine ⟨slice ∘ args,hSlice.comp hArgs,?_⟩
  intro state hLen hDigits
  let cells := List.ofFn fun i : Fin 42 =>
    let j := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm i
    unary (state.member 0 j.1 j.2).toNat
  have hNode' : node state.code = tup cells := hm 0 state (by simpa using hLen) hDigits
  change slice (tup [tup [node state.code,unary 0],unary 3]) = _
  rw [hNode',hs _ _ _ (by simp [cells]),List.drop_zero]
  apply congrArg tup
  apply List.ext_getElem
  · simp [cells]
  · intro j hj hk
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    let g : Fin 3 := ⟨j,by simpa only [List.length_ofFn] using hk⟩
    have hSmall : j < 3 := g.isLt
    have hIdx : ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm ⟨j,by omega⟩) = (0,g) := by
      apply (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      rfl
    rw [hIdx]

end QSampVerif
