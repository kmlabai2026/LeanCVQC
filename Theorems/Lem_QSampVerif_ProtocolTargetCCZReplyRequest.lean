import Theorems.Lem_QSampVerif_ProtocolTargetCCZPlacedContext
import Theorems.Lem_QSampVerif_ProtocolCCZUseReplies

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ TrapCode

/-- The three direct controls and their three corresponding controlled
calls share the same private cells. The H stages ignore this field. -/
def targetCCZControlOrdinal : Fin 10 → Fin 3 := ![0,0,0,0,0,1,1,2,2,0]

private theorem const_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

def TargetCCZReplyRequestSpec (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (f : Str → Str) : Prop :=
  ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (state : NativeCCZVerifierState) (incoming : Fin 6 → Str) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (π : Equiv.Perm (Positions v)) (raw : Str) (order : Fin 3 → Bool)
    (read : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
    (write : Fin (cczUseUpdateChoices tracks 0 s).length × Fin (3*7^v) ↪ Fin ambient)
    (readKeys : Fin (cczUseReadRoleCount s) → Str) (writeKeys : Fin (cczUseUpdateChoices tracks 0 s).length → Str),
    42 ≤ state.controls.length → (∀ entry ∈ state.controls, entry.length ≤ 2) →
    let member := state.member 0 0
    let readPlan := cczUseReadRole split tracks 0 s
    let writePlan := fun r : Fin (cczUseUpdateChoices tracks 0 s).length => (cczUseUpdateChoices tracks 0 s)[r]
    (∀ r, targetCCZUsePacketRecord R member incoming (readPlan r) =
      tup [wireList (List.ofFn fun j => read (r,j)),readKeys r]) →
    (∀ r, targetCCZUsePacketRecord R member incoming (writePlan r) =
      tup [wireList (List.ofFn fun j => write (r,j)),writeKeys r]) →
    let placed := cczPlacedKeyContext read (fun r => targetCCZUseKeyOrigin R fallback member (readPlan r))
      write (fun r => targetCCZUseKeyOrigin R fallback member (writePlan r))
    let g := targetCCZControlOrdinal s
    f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
      tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),unary (7^v),
      wireList (List.ofFn (flatTrapPermutation π)),raw,tup (List.ofFn fun g => [order g]),state.code]) =
      tup [unary s.val,tup [tup [unary (3*7^v),tup roster,placed,
        cczUseReplyContext π raw (state.privateControl 0 0 g) (order g),unary g.val],state.code]]

/-- Reconstruct one target native reply request from the same physical
charts that select its public command. The secret member order and the
prior decoded control are kept separate from the public selector word. -/
theorem targetCCZReplyRequestAt_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZReplyRequestSpec split tracks s f := by
  obtain ⟨placement,hPlacement,hp⟩ := targetCCZPlacedContextAt_polytime split tracks s
  obtain ⟨members,hMembers,hm⟩ := targetCCZCurrentMembers_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 2 (fun w : Str => [w.getD 0 false])
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose metaField hMeta hM using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨controls,hControls,hCtl⟩ := tupField_polytime (1 : Fin 2)
  let g := targetCCZControlOrdinal s
  obtain ⟨order,hOrder,ho⟩ := tupField_polytime g
  let member := members ∘ field 7
  have hMember : PolyTimeComputable member := hMembers.comp (hField 7)
  let chartArgs := [field 0,member,field 1,field 2]
  let placed (w : Str) := placement (tup (chartArgs.map fun f => f w))
  have hPlaced : PolyTimeComputable placed := by
    apply hPlacement.comp
    apply tuple_polytime chartArgs
    intro f hf
    simp only [chartArgs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hMember
  let ctls := controls ∘ field 7
  have hCtls : PolyTimeComputable ctls := hControls.comp (hField 7)
  let decoded (w : Str) := bit (lookup (tup [unary g.val,ctls w]))
  have hDecoded : PolyTimeComputable decoded := hBit.comp (hLookup.comp ((const_polytime _).tup2 hCtls))
  let ord := order ∘ field 6
  have hOrd : PolyTimeComputable ord := hOrder.comp (hField 6)
  let width := metaField 0 ∘ field 0
  let roster := metaField 3 ∘ field 0
  have hWidth : PolyTimeComputable width := (hMeta 0).comp (hField 0)
  have hRoster : PolyTimeComputable roster := (hMeta 3).comp (hField 0)
  let rawArgs := [width,field 3,field 4,field 5]
  let rawContext (w : Str) := tup (rawArgs.map fun f => f w)
  have hRawContext : PolyTimeComputable rawContext := by
    apply tuple_polytime rawArgs
    intro f hf
    simp only [rawArgs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hWidth | exact hField _
  let frame (w : Str) := tup [rawContext w,decoded w,ord w]
  have hFrame : PolyTimeComputable frame := by
    apply tuple_polytime [rawContext,decoded,ord]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hRawContext
    · exact hDecoded
    · exact hOrd
  let args := [width,roster,placed,frame,(fun _ : Str => unary g.val)]
  let run (w : Str) := tup (args.map fun f => f w)
  have hRun : PolyTimeComputable run := by
    apply tuple_polytime args
    intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hWidth | exact hRoster | exact hPlaced | exact hFrame | exact const_polytime _
  refine ⟨fun w => tup [unary s.val,tup [run w,field 7 w]],(const_polytime _).tup2 (hRun.tup2 (hField 7)),?_⟩
  intro v base height ambient original R state incoming fallback π raw secret read write readKeys writeKeys
    hLen hDigits publicMember readPlan writePlan hRead hWrite actualPlacement control
  let n := 3*7^v
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let secrets (j : Fin 3) := [secret j]
  let header : Fin 4 → Str := ![unary n,unary (4^height),unary base,tup original]
  let cells : Fin 8 → Str := ![tup (List.ofFn header),tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),
    unary (7^v),perm,raw,tup (List.ofFn secrets),state.code]
  let w := tup (List.ofFn cells)
  have hA (j : Fin 8) : field j w = cells j := hF j cells
  have hB (j : Fin 4) : metaField j (field 0 w) = header j := (congrArg (metaField j) (hA 0)).trans (hM j header)
  have hMember' : member w = tup (List.ofFn fun j : Fin 3 => unary (publicMember j).toNat) :=
    (congrArg members (hA 7)).trans (hm state hLen hDigits)
  have hPlaced' : placed w = actualPlacement := by
    change placement (tup [field 0 w,member w,field 1 w,field 2 w]) = _
    rw [hA 0,hMember',hA 1,hA 2]
    exact hp R publicMember incoming fallback read write readKeys writeKeys hRead hWrite
  have hOrd' : ord w = [secret g] := (congrArg order (hA 6)).trans (ho secrets)
  have hDecoded' : decoded w = [state.privateControl 0 0 g] := by
    have hCells : ctls w = tup state.controls := (congrArg controls (hA 7)).trans (hCtl ![tup state.pads,tup state.controls])
    have hFit : g.val < state.controls.length := by have := g.isLt; omega
    have hCell : state.controls[g.val].length ≤ 2 := hDigits _ (List.getElem_mem hFit)
    have hIndex : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by
      simp [NativeCCZVerifierState.controlIndex,finProdFinEquiv]
    change bit (lookup (tup [unary g.val,ctls w])) = _
    rw [hCells,hl _ _ hFit,hb _ hCell]
    simp only [NativeCCZVerifierState.privateControl,hIndex,List.getElem?_eq_getElem hFit,Option.getD_some]
  have hFrame' : frame w = cczUseReplyContext π raw (state.privateControl 0 0 g) (secret g) := by
    change tup [tup [metaField 0 (field 0 w),field 3 w,field 4 w,field 5 w],decoded w,ord w] = _
    rw [hB,hA,hA,hA,hDecoded',hOrd']
    rfl
  change tup [unary s.val,tup [tup [metaField 0 (field 0 w),metaField 3 (field 0 w),placed w,frame w,unary g.val],field 7 w]] = _
  rw [hB,hB,hPlaced',hFrame',hA]
  rfl

/-- Choose the actual native reply request from the literal stage index. -/
theorem targetCCZReplyRequest_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ s : Fin 10, TargetCCZReplyRequestSpec split tracks s (fun w => f (tup [unary s.val,w])) := by
  choose request hRequest hr using (fun s => targetCCZReplyRequestAt_polytime split tracks s)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let row (s : Fin 10) := request s ∘ pair 1
  let table (w : Str) := tup ((List.ofFn row).map fun f => f w)
  have hTable : PolyTimeComputable table := by
    apply tuple_polytime (List.ofFn row)
    intro f hf
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hf
    exact (hRequest s).comp (hPair 1)
  let f (w : Str) := lookup (tup [pair 0 w,table w])
  refine ⟨f,hLookup.comp ((hPair 0).tup2 hTable),?_⟩
  intro s
  have hAt : (fun w => f (tup [unary s.val,w])) = request s := by
    funext w
    let p := tup [unary s.val,w]
    have hTable' : table p = tup (List.ofFn fun r => request r w) := by
      simp only [table,row,List.map_ofFn,Function.comp_def,show pair 1 p = w from hP 1 ![unary s.val,w]]
    change lookup (tup [pair 0 p,table p]) = _
    rw [show pair 0 p = unary s.val from hP 0 ![unary s.val,w],hTable',hl _ _ (by simp),List.getElem_ofFn]
  rw [hAt]
  exact @hr s

end QSampVerif
