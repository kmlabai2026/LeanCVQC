import Theorems.Lem_QSampVerif_ProtocolCCZVerifierState
import Theorems.Lem_QSampVerif_CCZNativeUseKeyIds

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Absolute original ordered-gadget job for one of a child's controls.
Both members are endpoints of this same job and have the same hidden order. -/
def cczUseControlJob (base : ℕ) (i : Fin 14) (g : Fin 3) : ℕ :=
  base+229+(finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)

theorem cczUseControlJob_eq (base height : ℕ) (i : Fin 14) (g : Fin 3)
    (endpoint : Distillation.GadgetEndpoint 2) :
    (cczUseAuxKeyId base height (CCZNodeAuxPacket.gadget i g endpoint)).job = cczUseControlJob base i g := by
  unfold cczUseAuxKeyId cczUseControlJob
  change base+(229+((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).val) = _
  omega

theorem nativeCCZControlLocations_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (node base : ℕ) (i : Fin 14) (g : Fin 3),
      f (tup [unary node,unary base,unary i.val,unary g.val]) =
        tup [unary (NativeCCZVerifierState.controlIndex node i g),unary (cczUseControlJob base i g)] := by
  let offset := add (mul (constant 3) (argument (2 : Fin 4))) (argument 3)
  let cell := add (mul (constant 42) (argument (0 : Fin 4))) offset
  let job := add (add (argument (1 : Fin 4)) (constant 229)) offset
  obtain ⟨f,hf,h⟩ := repack_polytime
    (![fun a : Fin 4 → ℕ => 42*a 0+(3*a 2+a 3),fun a => a 1+229+(3*a 2+a 3)] : Fin 2 → (Fin 4 → ℕ) → ℕ)
    (by intro j; fin_cases j; exact cell; exact job)
  refine ⟨f,hf,?_⟩
  intro node base i g
  change f (input (![node,base,i.val,g.val] : Fin 4 → ℕ)) = _
  rw [h]
  change tup [unary (42*node+(3*i.val+g.val)),unary (base+229+(3*i.val+g.val))] = _
  have hIndex : ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).val = 3*i.val+g.val := by
    change g.val+3*i.val = _
    omega
  simp only [NativeCCZVerifierState.controlIndex,cczUseControlJob,hIndex]

/-- Read the private decoded control and the hidden member order without
revealing either. The order comes from the original run tape at that job. -/
theorem nativeCCZControlInputs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (node base : ℕ) (i : Fin 14) (g : Fin 3) (state : NativeCCZVerifierState) (orders : List Bool),
      NativeCCZVerifierState.controlIndex node i g < state.controls.length →
      cczUseControlJob base i g < orders.length →
      (∀ k ∈ state.controls,k.length ≤ 2) →
      f (tup [tup [unary node,unary base,unary i.val,unary g.val],state.code,tup (orders.map fun b => [b])]) =
        tup [unary (NativeCCZVerifierState.controlIndex node i g),[state.privateControl node i g],
          [orders.getD (cczUseControlJob base i g) false]] := by
  obtain ⟨places,hPlaces,hp⟩ := nativeCCZControlLocations_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => [w.getD 0 false])
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let whereAt (j : Fin 2) := pair j ∘ places ∘ field 0
  have hWhere (j : Fin 2) : PolyTimeComputable (whereAt j) := (hPair j).comp (hPlaces.comp (hField 0))
  let controls := pair 1 ∘ field 1
  have hControls : PolyTimeComputable controls := (hPair 1).comp (hField 1)
  let decoded (w : Str) := bit (lookup (tup [whereAt 0 w,controls w]))
  have hDecoded : PolyTimeComputable decoded := hBit.comp (hLookup.comp ((hWhere 0).tup2 hControls))
  let order (w : Str) := lookup (tup [whereAt 1 w,field 2 w])
  have hOrder : PolyTimeComputable order := hLookup.comp ((hWhere 1).tup2 (hField 2))
  refine ⟨fun w => tup [whereAt 0 w,decoded w,order w],tuple_polytime [whereAt 0,decoded,order] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hWhere 0
    · exact hDecoded
    · exact hOrder
  intro node base i g state orders hIndex hOrder hWidth
  let cell := NativeCCZVerifierState.controlIndex node i g
  let job := cczUseControlJob base i g
  let addr := tup [unary node,unary base,unary i.val,unary g.val]
  let entries := orders.map fun b => [b]
  let args : Fin 3 → Str := ![addr,state.code,tup entries]
  let w := tup (List.ofFn args)
  have hA (j : Fin 3) : field j w = args j := hF j args
  have he : places (field 0 w) = tup [unary cell,unary job] := by
    rw [show field 0 w = addr from hA 0]
    exact hp node base i g
  have hB (j : Fin 2) : whereAt j w = (![unary cell,unary job] : Fin 2 → Str) j :=
    (congrArg (pair j) he).trans (hP j ![unary cell,unary job])
  have hTable : controls w = tup state.controls := (congrArg (pair 1) (hA 1)).trans (hP 1 ![tup state.pads,tup state.controls])
  have hDecoded' : decoded w = [state.privateControl node i g] := by
    change bit (lookup (tup [whereAt 0 w,controls w])) = _
    rw [show whereAt 0 w = unary cell from hB 0,hTable,hl _ _ hIndex,hb _ (hWidth _ (List.getElem_mem hIndex))]
    simp only [NativeCCZVerifierState.privateControl,List.getElem?_eq_getElem hIndex,Option.getD_some]
  have hOrder' : order w = [orders.getD job false] := by
    change lookup (tup [whereAt 1 w,field 2 w]) = _
    rw [show whereAt 1 w = unary job from hB 1,show field 2 w = tup entries from hA 2,hl _ _ (by
      simpa only [entries,List.length_map] using hOrder),List.getElem_map,List.getD_eq_getElem _ _ hOrder]
  change tup [whereAt 0 w,decoded w,order w] = _
  rw [show whereAt 0 w = unary cell from hB 0,hDecoded',hOrder']

end QSampVerif.TriorthogonalCCZ
