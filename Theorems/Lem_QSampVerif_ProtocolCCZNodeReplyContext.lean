import Theorems.Lem_QSampVerif_ProtocolCCZControlLookup
import Theorems.Lem_QSampVerif_ProtocolCCZUseRoundPayload
import Theorems.Lem_QSampVerif_UnaryVariableDivision

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode HonestSourceEval UnaryTupleArithmetic

/-- Direct stages and their following controlled CNOT use the same
chronological private control cell. The H stages ignore its contents. -/
def cczUseControlGroup (s : Fin 10) : Fin 3 := ![0,0,0,0,0,1,1,2,2,0] s

def cczNodeReplyContext {v : ℕ} (π : Equiv.Perm (Positions v)) (raw : Str)
    (roster : List Str) (placed : Str) (state : NativeCCZVerifierState)
    (node base : ℕ) (orders : List Bool) : Str :=
  tup [unary (3*7^v),tup roster,placed,cczStaticReplyContext π raw,state.code,
    unary node,unary base,tup (orders.map fun b => [b])]

private theorem nativeCCZUseCutAddress_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (i : Fin 14) (s : Fin 10),
      f (unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,s)).val) =
        tup [unary i.val,unary s.val,unary (cczUseControlGroup s).val] := by
  let k := argument (0 : Fin 1)
  let child := UnaryVariableDivision.div k (constant 10)
  let stage := sub k (mul child (constant 10))
  obtain ⟨coordinates,hCoordinates,hc⟩ := repack_polytime
    (![fun a : Fin 1 → ℕ => a 0/10,fun a => a 0-a 0/10*10] : Fin 2 → (Fin 1 → ℕ) → ℕ)
    (by intro j; fin_cases j; exact child; exact stage)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  let groups := List.ofFn (fun j : Fin 10 => unary (cczUseControlGroup j).val)
  let fixed := StringTransducers.rewriteBits (tup groups) [] (fun _ => [])
  have hFixed : PolyTimeComputable fixed := StringTransducers.rewriteBits_polytime ..
  let cut := coordinates ∘ selfDelim
  have hCut : PolyTimeComputable cut := hCoordinates.comp StringTransducers.selfDelim_polytime
  let readChild := pair 0 ∘ cut
  let readStage := pair 1 ∘ cut
  have hChild : PolyTimeComputable readChild := (hPair 0).comp hCut
  have hStage : PolyTimeComputable readStage := (hPair 1).comp hCut
  let group (w : Str) := lookup (tup [readStage w,fixed w])
  have hGroup : PolyTimeComputable group := hLookup.comp (hStage.tup2 hFixed)
  refine ⟨fun w => tup [readChild w,readStage w,group w],tuple_polytime [readChild,readStage,group] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hChild
    · exact hStage
    · exact hGroup
  intro i s
  let ix := ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,s)).val
  let w := unary ix
  have hIx : ix = s.val+10*i.val := rfl
  have hs := s.isLt
  have hD : ix/10 = i.val := by omega
  have hR : ix-ix/10*10 = s.val := by omega
  have hAt : cut w = tup [unary i.val,unary s.val] := by
    have hI : selfDelim w = input (![ix] : Fin 1 → ℕ) := by simp [w,input,tup]
    change coordinates (selfDelim w) = _
    rw [hI,hc]
    change tup [unary (ix/10),unary (ix-ix/10*10)] = _
    rw [hR,hD]
  have h1 : readChild w = unary i.val := (congrArg (pair 0) hAt).trans (hp 0 ![unary i.val,unary s.val])
  have h2 : readStage w = unary s.val := (congrArg (pair 1) hAt).trans (hp 1 ![unary i.val,unary s.val])
  have hFixed' : fixed w = tup groups := by simp [fixed,StringTransducers.rewriteBits]
  have hGroup' : group w = unary (cczUseControlGroup s).val := by
    change lookup (tup [readStage w,fixed w]) = _
    rw [h2,hFixed',hl _ _ (by simp [groups]),List.getElem_ofFn]
  change tup [readChild w,readStage w,group w] = _
  rw [h1,h2,hGroup']

/-- Repack one original child/cut and its private control inputs for the
uniform ten-stage authenticated reply compiler. -/
theorem nativeCCZUseReplyPayloadFromNode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient writes : ℕ} {roster : List Str} (i : Fin 14) (stage : Fin 10)
      (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) writes ambient roster)
      (π : Equiv.Perm (Positions v)) (raw : Str) (state : NativeCCZKeyState v)
      (node base : ℕ) (orders : List Bool),
      let g := cczUseControlGroup stage
      let s := state.verifierState
      let cell := NativeCCZVerifierState.controlIndex node i g
      let decoded := s.privateControl node i g
      let order := orders.getD (cczUseControlJob base i g) false
      cell < s.controls.length → cczUseControlJob base i g < orders.length → (∀ w ∈ s.controls,w.length ≤ 2) →
      f (tup [unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,stage)).val,
        cczNodeReplyContext π raw roster P.code s node base orders]) =
        tup [unary stage.val,tup [P.payload (cczUseReplyContext π raw decoded order) cell,s.code]] := by
  obtain ⟨address,hAddress,ha⟩ := nativeCCZUseCutAddress_polytime
  obtain ⟨control,hControl,hc⟩ := nativeCCZControlInputs_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose pos hPos hP using (fun j : Fin 3 => tupField_polytime j)
  let cut (j : Fin 3) := pos j ∘ address ∘ pair 0
  have hCut (j : Fin 3) : PolyTimeComputable (cut j) := (hPos j).comp (hAddress.comp (hPair 0))
  let fieldAt (j : Fin 8) := field j ∘ pair 1
  have hFieldAt (j : Fin 8) : PolyTimeComputable (fieldAt j) := (hField j).comp (hPair 1)
  let coords (w : Str) := tup [fieldAt 5 w,fieldAt 6 w,cut 0 w,cut 2 w]
  have hCoords : PolyTimeComputable coords := by
    apply tuple_polytime [fieldAt 5,fieldAt 6,cut 0,cut 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hFieldAt 5
    · exact hFieldAt 6
    · exact hCut 0
    · exact hCut 2
  let keyInfo (w : Str) := control (tup [coords w,fieldAt 4 w,fieldAt 7 w])
  have hKeyInfo : PolyTimeComputable keyInfo := by
    apply hControl.comp
    apply tuple_polytime [coords,fieldAt 4,fieldAt 7]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCoords
    · exact hFieldAt 4
    · exact hFieldAt 7
  let bit (j : Fin 3) := pos j ∘ keyInfo
  have hBit (j : Fin 3) : PolyTimeComputable (bit j) := (hPos j).comp hKeyInfo
  let reply (w : Str) := tup [fieldAt 3 w,bit 1 w,bit 2 w]
  have hReply : PolyTimeComputable reply := by
    apply tuple_polytime [fieldAt 3,bit 1,bit 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hFieldAt 3
    · exact hBit 1
    · exact hBit 2
  let payload (w : Str) := tup [fieldAt 0 w,fieldAt 1 w,fieldAt 2 w,reply w,bit 0 w]
  have hPayload : PolyTimeComputable payload := by
    apply tuple_polytime [fieldAt 0,fieldAt 1,fieldAt 2,reply,bit 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hFieldAt 0
    · exact hFieldAt 1
    · exact hFieldAt 2
    · exact hReply
    · exact hBit 0
  refine ⟨fun w => tup [cut 1 w,tup [payload w,fieldAt 4 w]],(hCut 1).tup2 (hPayload.tup2 (hFieldAt 4)),?_⟩
  intro v ambient writes roster i stage P π raw state node base orders g s cell decoded order hCell hOrder hWidth
  let idx := unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,stage)).val
  let con := cczNodeReplyContext π raw roster P.code s node base orders
  let w := tup [idx,con]
  let a : Fin 8 → Str := ![unary (3*7^v),tup roster,P.code,cczStaticReplyContext π raw,s.code,
    unary node,unary base,tup (orders.map fun b => [b])]
  let b : Fin 3 → Str := ![unary i.val,unary stage.val,unary g.val]
  have h1 : pair 1 w = con := hp 1 ![idx,con]
  have hA (j : Fin 8) : fieldAt j w = a j := (congrArg (field j) h1).trans (hF j a)
  have hAddress' : address (pair 0 w) = tup (List.ofFn b) :=
    (congrArg address (hp 0 ![idx,con])).trans (ha i stage)
  have hB (j : Fin 3) : cut j w = b j := (congrArg (pos j) hAddress').trans (hP j b)
  have hCoords' : coords w = tup [unary node,unary base,unary i.val,unary g.val] := by
    change tup [fieldAt 5 w,fieldAt 6 w,cut 0 w,cut 2 w] = _
    rw [hA,hA,hB,hB]
    rfl
  have hKey : keyInfo w = tup [unary cell,[decoded],[order]] := by
    change control (tup [coords w,fieldAt 4 w,fieldAt 7 w]) = _
    rw [hCoords',hA,hA]
    exact hc node base i g s orders hCell hOrder hWidth
  have hBit' (j : Fin 3) : bit j w = (![unary cell,[decoded],[order]] : Fin 3 → Str) j :=
    (congrArg (pos j) hKey).trans (hP j ![unary cell,[decoded],[order]])
  have hReply' : reply w = cczUseReplyContext π raw decoded order := by
    change tup [fieldAt 3 w,bit 1 w,bit 2 w] = _
    rw [hA,hBit',hBit']
    rfl
  have hPayload' : payload w = P.payload (cczUseReplyContext π raw decoded order) cell := by
    change tup [fieldAt 0 w,fieldAt 1 w,fieldAt 2 w,reply w,bit 0 w] = _
    rw [hA,hA,hA,hReply',hBit']
    rfl
  change tup [cut 1 w,tup [payload w,fieldAt 4 w]] = _
  rw [hB,hPayload',hA]
  rfl

end QSampVerif.TriorthogonalCCZ
