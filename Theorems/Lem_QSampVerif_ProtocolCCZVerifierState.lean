import Theorems.Lem_QSampVerif_NativePacketPadStore
import Theorems.Lem_QSampVerif_NativeAuthenticatedReplyGuard
import Theorems.Lem_QSampVerif_CCZNativeRosterRetained

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- A successful private CCZ replay keeps the current packet keys and the
decoded controls at their original physical and chronological addresses. -/
structure NativeCCZVerifierState where
  pads : List Str
  controls : List Str

def NativeCCZVerifierState.code (s : NativeCCZVerifierState) : Str := tup [tup s.pads,tup s.controls]

def NativeCCZVerifierState.initial (wires nodes : ℕ) : NativeCCZVerifierState :=
  ⟨List.replicate wires [],List.replicate (42*nodes) []⟩

def NativeCCZVerifierState.controlIndex (node : ℕ) (i : Fin 14) (g : Fin 3) : ℕ :=
  42*node + (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)

def NativeCCZVerifierState.privateControl (s : NativeCCZVerifierState) (node : ℕ) (i : Fin 14) (g : Fin 3) : Bool :=
  (s.controls[controlIndex node i g]?.getD []).getD 0 false

def NativeCCZVerifierState.member (s : NativeCCZVerifierState) (node : ℕ) (i : Fin 14) (g : Fin 3) : Bool :=
  (s.controls[controlIndex node i g]?.getD []).getD 1 false

theorem NativeCCZVerifierState.controlIndex_lt {node nodes : ℕ} (h : node < nodes) (i : Fin 14) (g : Fin 3) :
    NativeCCZVerifierState.controlIndex node i g < 42*nodes := by
  have hi := ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).isLt
  unfold NativeCCZVerifierState.controlIndex
  omega

theorem nativeFramedEmptyTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n : ℕ, f (unary n) = tup (List.replicate n []) := by
  let f := StringTransducers.rewriteBits [] [] (fun _ => selfDelim [])
  refine ⟨f,StringTransducers.rewriteBits_polytime ..,?_⟩
  intro n
  induction n with
  | zero => rfl
  | succ n =>
    change selfDelim [] ++ f (unary n) = selfDelim [] ++ tup (List.replicate n [])
    rw [‹f (unary n) = _›]

theorem nativeCCZInitialState_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ wires nodes : ℕ, f (tup [unary wires,unary nodes]) = (NativeCCZVerifierState.initial wires nodes).code := by
  obtain ⟨empty,hEmpty,he⟩ := nativeFramedEmptyTable_polytime
  obtain ⟨controls,hControls,hc⟩ := mul (constant 42) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let slots := controls ∘ selfDelim ∘ field 1
  have hSlots : PolyTimeComputable slots := hControls.comp (StringTransducers.selfDelim_polytime.comp (hField 1))
  refine ⟨fun w => tup [empty (field 0 w),empty (slots w)],(hEmpty.comp (hField 0)).tup2 (hEmpty.comp hSlots),?_⟩
  intro wires nodes
  let w := tup [unary wires,unary nodes]
  have h0 : field 0 w = unary wires := hF 0 ![unary wires,unary nodes]
  have h1 : field 1 w = unary nodes := hF 1 ![unary wires,unary nodes]
  have hs : slots w = unary (42*nodes) := by
    change controls (selfDelim (field 1 w)) = _
    rw [h1]
    have h : selfDelim (unary nodes) = input (![nodes] : Fin 1 → ℕ) := by simp [input,tup]
    rw [h]
    exact hc ![nodes]
  change tup [empty (field 0 w),empty (slots w)] = _
  rw [h0,hs,he,he]
  rfl

private theorem nativeOptionFlag_polytime : PolyTimeComputable (fun w : Str => unary (w.head?.getD false).toNat) := by
  let keep (s : Option Bool) (b : Bool) := s.or (some b)
  have hHead (s : Option Bool) (w : Str) : w.foldl keep s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons b w ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  have hEq : (fun w : Str => unary ((w.foldl keep none).getD false).toNat) =
      fun w => unary (w.head?.getD false).toNat := by
    funext w
    rw [hHead]
    rfl
  exact hEq ▸ FiniteStateReadout.polytime keep (fun s => unary (s.getD false).toNat) none

private theorem nativeDropFlag_polytime : PolyTimeComputable (List.drop 1 : Str → Str) := by
  obtain ⟨slice,hSlice,hs⟩ := Distillation.rawBitSlice_polytime
  obtain ⟨subtract,hSubtract,hd⟩ := sub (argument (0 : Fin 1)) (constant 1)
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  let count (w : Str) := subtract (selfDelim (unary w.length))
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  have hCount : PolyTimeComputable count := hSubtract.comp
    (StringTransducers.selfDelim_polytime.comp unaryLength_polytime)
  have hId : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact h ▸ StringTransducers.rewriteBits_polytime ..
  let strip (w : Str) := slice (tup [w,one w,count w])
  have hPPT : PolyTimeComputable strip := hSlice.comp (tuple_polytime [id,one,count] (by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hId
    · exact hOne
    · exact hCount))
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨select,hSelect,ho⟩ := ifLt (argument (0 : Fin 1)) (constant 1) (constant 0) (constant 1)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let idx (w : Str) := select (selfDelim (unary w.length))
  have hIdx : PolyTimeComputable idx := hSelect.comp (StringTransducers.selfDelim_polytime.comp unaryLength_polytime)
  have hEq : (fun w => lookup (tup [idx w,tup [empty w,strip w]])) = (List.drop 1 : Str → Str) := by
    funext w
    have hk : idx w = unary (if w.length < 1 then 0 else 1) := by
      change select (selfDelim (unary w.length)) = _
      have hI : selfDelim (unary w.length) = input (![w.length] : Fin 1 → ℕ) := by simp [input,tup]
      rw [hI]
      exact ho ![w.length]
    rw [hk]
    cases w with
    | nil =>
      change lookup (tup [unary 0,tup [empty [],strip []]]) = []
      rw [hl _ _ (by simp)]
      rfl
    | cons b w =>
      have hL : ¬ (b::w).length < 1 := by simp
      rw [if_neg hL,hl _ _ (by simp)]
      change slice (tup [b::w,one (b::w),count (b::w)]) = w
      have h0 : one (b::w) = unary 1 := by simp [one,StringTransducers.rewriteBits,unary]
      have h1 : count (b::w) = unary w.length := by
        change subtract (selfDelim (unary (w.length+1))) = _
        have hI : selfDelim (unary (w.length+1)) = input (![w.length+1] : Fin 1 → ℕ) := by simp [input,tup]
        rw [hI,hd]
        rfl
      rw [h0,h1,hs _ _ _ (by simp [Nat.add_comm]),List.drop_succ_cons,List.drop_zero,List.take_length]
  exact hEq ▸ hLookup.comp (hIdx.tup2 (hEmpty.tup2 hPPT))

/-- Run the next native response check only on an accepted state. The
response callback takes the original payload followed by the unframed state. -/
theorem nativeVerifierStateBind_polytime {advance : Str → Str} (hAdvance : PolyTimeComputable advance) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ payload (state : Option Str),
      f (tup [payload,encOpt state]) = match state with
        | none => [false]
        | some s => advance (tup [payload,s]) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let yes (w : Str) := advance (tup [field 0 w,(field 1 w).drop 1])
  have hYes : PolyTimeComputable yes := hAdvance.comp ((hField 0).tup2 (nativeDropFlag_polytime.comp (hField 1)))
  let no := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hNo : PolyTimeComputable no := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => lookup (tup [unary ((field 1 w).head?.getD false).toNat,tup [no w,yes w]]),
    hLookup.comp ((nativeOptionFlag_polytime.comp (hField 1)).tup2 (hNo.tup2 hYes)),?_⟩
  intro payload state
  let w := tup [payload,encOpt state]
  have h0 : field 0 w = payload := hF 0 ![payload,encOpt state]
  have h1 : field 1 w = encOpt state := hF 1 ![payload,encOpt state]
  change lookup (tup [unary ((field 1 w).head?.getD false).toNat,tup [no w,yes w]]) = _
  rw [h1]
  cases state with
  | none =>
    change lookup (tup [unary 0,tup [no w,yes w]]) = [false]
    rw [hl _ _ (by simp)]
    simp [no,StringTransducers.rewriteBits]
  | some s =>
    change lookup (tup [unary 1,tup [no w,yes w]]) = advance (tup [payload,s])
    rw [hl _ _ (by simp)]
    change advance (tup [field 0 w,(field 1 w).drop 1]) = _
    rw [h0,h1]
    rfl

/-- An inactive verifier state emits the ordinary empty command. An
active state passes the same context and state bytes to its callback. -/
theorem nativeVerifierStateOutput_polytime {send : Str → Str} (hSend : PolyTimeComputable send) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ payload (state : Option Str),
      f (tup [payload,encOpt state]) = (state.map fun s => send (tup [payload,s])).getD [] := by
  have hTagged : PolyTimeComputable (fun w => true :: send w) := (StringTransducers.prepend_polytime [true]).comp hSend
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hTagged
  refine ⟨(List.drop 1) ∘ bind,nativeDropFlag_polytime.comp hBind,?_⟩
  intro payload state
  change (bind (tup [payload,encOpt state])).drop 1 = _
  rw [hb]
  cases state <;> rfl

def nativeVerifierStateVerdict (w : Str) : Option Str := if w.head?.getD false then some [] else none

theorem nativeVerifierStateVerdict_polytime : PolyTimeComputable (fun w => encOpt (nativeVerifierStateVerdict w)) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let words := StringTransducers.rewriteBits (tup [[false],[true]]) [] (fun _ => [])
  have hWords : PolyTimeComputable words := StringTransducers.rewriteBits_polytime ..
  have hEq : (fun w => lookup (tup [unary (w.head?.getD false).toNat,words w])) =
      fun w => encOpt (nativeVerifierStateVerdict w) := by
    funext w
    have hW : words w = tup [[false],[true]] := by simp [words,StringTransducers.rewriteBits]
    rw [hW]
    cases h : w.head?.getD false
    · change lookup (tup [unary 0,tup [[false],[true]]]) = _
      rw [hl _ 0 (by simp)]
      simp [nativeVerifierStateVerdict,h,encOpt]
    · change lookup (tup [unary 1,tup [[false],[true]]]) = _
      rw [hl _ 1 (by simp)]
      simp [nativeVerifierStateVerdict,h,encOpt]
  exact hEq ▸ hLookup.comp (nativeOptionFlag_polytime.tup2 hWords)

theorem nativeVerifierStateVerdict_at (state : Option Str) :
    nativeVerifierStateVerdict (encOpt state) = state.map (fun _ => []) := by
  cases state <;> rfl

/-- Preserve the chronological controls when a physical pad patch accepts. -/
theorem nativeCCZCommitPads_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (indices : Fin roles → ℕ) (patch : Option (Fin roles → Str)) (state : NativeCCZVerifierState),
      (∀ r, indices r < state.pads.length) →
      f (tup [tup (List.ofFn fun r => unary (indices r)),encOpt (patch.map (tup ∘ List.ofFn)),state.code]) =
        encOpt (patch.map fun keys => ({state with pads := nativePadStoreWrite indices keys state.pads}).code) := by
  obtain ⟨commit,hCommit,hc⟩ := nativePadStoreCommit_polytime roles
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pos hPos hp using (fun j : Fin 2 => tupField_polytime j)
  let proposed (w : Str) := commit (tup [field 0 w,field 1 w,pos 0 (field 2 w)])
  have hProposed : PolyTimeComputable proposed := by
    apply hCommit.comp
    apply tuple_polytime [field 0,field 1,pos 0 ∘ field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact (hPos 0).comp (hField 2)
  let pack (w : Str) := true :: tup [pos 1 w,pos 0 w]
  have hPack : PolyTimeComputable pack := (StringTransducers.prepend_polytime [true]).comp ((hPos 1).tup2 (hPos 0))
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hPack
  refine ⟨fun w => bind (tup [pos 1 (field 2 w),proposed w]),hBind.comp (((hPos 1).comp (hField 2)).tup2 hProposed),?_⟩
  intro indices patch state hFit
  let a : Fin 3 → Str := ![tup (List.ofFn fun r => unary (indices r)),encOpt (patch.map (tup ∘ List.ofFn)),state.code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hPad : pos 0 (field 2 w) = tup state.pads := (congrArg (pos 0) (hA 2)).trans (hp 0 ![tup state.pads,tup state.controls])
  have hControl : pos 1 (field 2 w) = tup state.controls := (congrArg (pos 1) (hA 2)).trans (hp 1 ![tup state.pads,tup state.controls])
  have hProp : proposed w = encOpt (patch.map fun keys => tup (nativePadStoreWrite indices keys state.pads)) := by
    change commit (tup [field 0 w,field 1 w,pos 0 (field 2 w)]) = _
    rw [hA,hA,hPad]
    exact hc indices patch state.pads hFit
  change bind (tup [pos 1 (field 2 w),proposed w]) = _
  rw [hControl,hProp,hb]
  cases patch with
  | none => rfl
  | some keys =>
    let new := tup (nativePadStoreWrite indices keys state.pads)
    change true :: tup [pos 1 (tup [tup state.controls,new]),pos 0 (tup [tup state.controls,new])] = _
    rw [show pos 1 (tup [tup state.controls,new]) = new from hp 1 ![tup state.controls,new],
      show pos 0 (tup [tup state.controls,new]) = tup state.controls from hp 0 ![tup state.controls,new]]
    rfl

/-- The strict control reply records the private decoded bit and the
masked public member in the same chronological cell. -/
theorem nativeCCZCommitControl_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (index : ℕ) (control : Option Str) (state : NativeCCZVerifierState), index < state.controls.length →
      f (tup [unary index,encOpt control,state.code]) =
        encOpt (control.map fun bits => ({state with controls := state.controls.set index bits}).code) := by
  obtain ⟨set,hSet,hs⟩ := framedListSet_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let address := pair 0 ∘ pair 0
  let old := pair 1 ∘ pair 0
  let pads := pair 0 ∘ old
  let controls := pair 1 ∘ old
  have hAddr : PolyTimeComputable address := (hPair 0).comp (hPair 0)
  have hOld : PolyTimeComputable old := (hPair 1).comp (hPair 0)
  have hPads : PolyTimeComputable pads := (hPair 0).comp hOld
  have hControls : PolyTimeComputable controls := (hPair 1).comp hOld
  let update (w : Str) := set (tup [controls w,address w,pair 1 w])
  have hUpdate : PolyTimeComputable update := by
    apply hSet.comp
    apply tuple_polytime [controls,address,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hControls
    · exact hAddr
    · exact hPair 1
  let success (w : Str) := true :: tup [pads w,update w]
  have hSuccess : PolyTimeComputable success := (StringTransducers.prepend_polytime [true]).comp (hPads.tup2 hUpdate)
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hSuccess
  refine ⟨fun w => bind (tup [tup [field 0 w,field 2 w],field 1 w]),
    hBind.comp (((hField 0).tup2 (hField 2)).tup2 (hField 1)),?_⟩
  intro index control state hi
  let a : Fin 3 → Str := ![unary index,encOpt control,state.code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  change bind (tup [tup [field 0 w,field 2 w],field 1 w]) = _
  rw [show field 0 w = unary index from hA 0,show field 2 w = state.code from hA 2,
    show field 1 w = encOpt control from hA 1,hb]
  cases control with
  | none => rfl
  | some bits =>
    let context := tup [unary index,state.code]
    let q := tup [context,bits]
    have h0 : pair 0 q = context := hp 0 ![context,bits]
    have h1 : pair 1 q = bits := hp 1 ![context,bits]
    have hIndex : address q = unary index := (congrArg (pair 0) h0).trans (hp 0 ![unary index,state.code])
    have hOld' : old q = state.code := (congrArg (pair 1) h0).trans (hp 1 ![unary index,state.code])
    have hPads' : pads q = tup state.pads := (congrArg (pair 0) hOld').trans (hp 0 ![tup state.pads,tup state.controls])
    have hControls' : controls q = tup state.controls := (congrArg (pair 1) hOld').trans (hp 1 ![tup state.pads,tup state.controls])
    change true :: tup [pads q,set (tup [controls q,address q,pair 1 q])] = _
    rw [hPads',hControls',hIndex,h1,hs _ _ _ hi]
    rfl

/-- Read the forty-two public masked choices in the native node's roster
order. The private control bit stays in the verifier state. -/
theorem nativeCCZNodeMembers_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (node : ℕ) (state : NativeCCZVerifierState), 42*(node+1) ≤ state.controls.length →
      (∀ entry ∈ state.controls, entry.length ≤ 2) →
      f (tup [unary node,state.code]) = cczPublicMemberWord (state.member node) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => unary (w.getD 1 false).toNat)
  choose offset hOffset ho using (fun j : Fin 42 => add (mul (constant 42) (argument (0 : Fin 1))) (constant j.val))
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  let number := selfDelim ∘ pair 0
  let controls := pair 1 ∘ pair 1
  have hNumber : PolyTimeComputable number := StringTransducers.selfDelim_polytime.comp (hPair 0)
  have hControls : PolyTimeComputable controls := (hPair 1).comp (hPair 1)
  let cell (j : Fin 42) (w : Str) := bit (lookup (tup [offset j (number w),controls w]))
  have hCell (j : Fin 42) : PolyTimeComputable (cell j) := hBit.comp (hLookup.comp (((hOffset j).comp hNumber).tup2 hControls))
  refine ⟨fun w => tup ((List.ofFn cell).map fun f => f w),tuple_polytime (List.ofFn cell) ?_,?_⟩
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact hCell j
  intro node s hFit hWidth
  let w := tup [unary node,s.code]
  have h0 : pair 0 w = unary node := hp 0 ![unary node,s.code]
  have h1 : pair 1 w = s.code := hp 1 ![unary node,s.code]
  have hN : number w = input (![node] : Fin 1 → ℕ) := by
    change selfDelim (pair 0 w) = _
    rw [h0]
    simp [input,tup]
  have hC : controls w = tup s.controls := (congrArg (pair 1) h1).trans (hp 1 ![tup s.pads,tup s.controls])
  let p (j : Fin 42) := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm j
  have hAt (j : Fin 42) : cell j w = unary (s.member node (p j).1 (p j).2).toNat := by
    let index := 42*node+j.val
    have hj := j.isLt
    have hL : index < s.controls.length := by dsimp [index]; omega
    have hI : offset j (number w) = unary index := hN ▸ ho j ![node]
    have hW : s.controls[index].length ≤ 2 := hWidth _ (List.getElem_mem hL)
    have hIdx : NativeCCZVerifierState.controlIndex node (p j).1 (p j).2 = index := by
      change 42*node + ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (p j)).val = index
      rw [show (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (p j) = j from Equiv.apply_symm_apply _ _]
    change bit (lookup (tup [offset j (number w),controls w])) = _
    rw [hI,hC,hl _ _ hL,hb _ hW]
    simp only [NativeCCZVerifierState.member,hIdx,List.getElem?_eq_getElem hL,Option.getD_some]
  change tup ((List.ofFn cell).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt,cczPublicMemberWord,p]

end QSampVerif
