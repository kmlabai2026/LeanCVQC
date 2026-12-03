import Theorems.Lem_QSampVerif_ProtocolTargetNativeSchedule
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout Distillation

/-- The literal quantum commands of the target suffix. A CCZ use is
recorded as its ten native read stages, including the three prelude
CNOTs in stages zero and one. -/
inductive TargetReadRound where
  | hadamard (instruction : ℕ)
  | ccz (instruction : ℕ) (stage : Fin 10)
  | terminalZ (output : ℕ)
  deriving DecidableEq

namespace TargetReadRound

def code : TargetReadRound → Str
  | .hadamard i => tup [unary 0,unary i,unary 0]
  | .ccz i stage => tup [unary 1,unary i,unary stage.val]
  | .terminalZ i => tup [unary 2,unary i,unary 0]

def gateRounds (tag : Bool) (i : ℕ) : List TargetReadRound :=
  if tag then List.ofFn (.ccz i) else [.hadamard i]

@[simp] theorem gateRounds_hadamard (i : ℕ) : gateRounds false i = [.hadamard i] := rfl
@[simp] theorem gateRounds_ccz (i : ℕ) : gateRounds true i = List.ofFn (.ccz i) := rfl

end TargetReadRound

private def targetReadGatePrefix (lam : ℕ) (C : TargetCircuit) (n : ℕ) : List TargetReadRound :=
  let tags := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  (List.range n).flatMap (fun i => TargetReadRound.gateRounds (tags.getD i false) i)

/-- Execute compiled instructions in order and then read the designated
logical outputs in the original target output order. -/
def targetReadRounds (lam : ℕ) (C : TargetCircuit) : List TargetReadRound :=
  targetReadGatePrefix lam C (compiledTargetWord lam C).length ++
    (List.range (targetTerminalWires lam C).length).map .terminalZ

def targetReadGateStart (lam : ℕ) (C : TargetCircuit) (i : ℕ) : ℕ :=
  (targetReadGatePrefix lam C i).length

private theorem targetReadRound_gate (lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length) (r : ℕ)
    (h : r < (TargetReadRound.gateRounds (PhysicalEmitter.gateTag ((compiledTargetWord lam C)[i])) i.val).length) :
    (targetReadRounds lam C)[targetReadGateStart lam C i.val+r]? =
      (TargetReadRound.gateRounds (PhysicalEmitter.gateTag ((compiledTargetWord lam C)[i])) i.val)[r]? := by
  let word := compiledTargetWord lam C
  let tags := word.map PhysicalEmitter.gateTag
  let step (j : ℕ) := TargetReadRound.gateRounds (tags.getD j false) j
  let before := (List.range i.val).flatMap step
  let next := TargetReadRound.gateRounds (PhysicalEmitter.gateTag word[i]) i.val
  let rest := ((List.range word.length).drop (i.val+1)).flatMap step
  have hI : i.val < (List.range word.length).length := by simpa only [List.length_range] using i.isLt
  have hRange : List.range word.length = List.range i.val ++ i.val :: (List.range word.length).drop (i.val+1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.range word.length)]
    rw [List.take_range,Nat.min_eq_left i.isLt.le,List.drop_eq_getElem_cons hI,List.getElem_range]
  have hStep : step i.val = next := by
    have hTag : i.val < tags.length := by simpa only [tags,List.length_map] using i.isLt
    change TargetReadRound.gateRounds (tags.getD i.val false) i.val = _
    rw [List.getD_eq_getElem _ _ hTag,List.getElem_map]
    rfl
  have hAll : targetReadGatePrefix lam C word.length = before ++ next ++ rest := by
    change (List.range word.length).flatMap step = _
    conv_lhs => rw [hRange]
    rw [List.flatMap_append,List.flatMap_cons,hStep,List.append_assoc]
  change (targetReadGatePrefix lam C word.length ++ _)[before.length+r]? = next[r]?
  rw [hAll,List.append_assoc,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left h]

/-- At the actual start index of a compiled H, the suffix issues its
one Bell read before later instructions can use the surviving packet. -/
theorem targetReadRound_hadamard (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
    (wire : Fin (ambientWidth C.n (targetTicketBits lam C))) (h : (compiledTargetWord lam C)[i] = .h wire) :
    (targetReadRounds lam C)[targetReadGateStart lam C i.val]? = some (.hadamard i.val) := by
  have ht := targetReadRound_gate lam C i 0 (by rw [h]; change 0 < 1; decide)
  rw [h] at ht
  change (targetReadRounds lam C)[targetReadGateStart lam C i.val+0]? = some (.hadamard i.val) at ht
  simpa only [Nat.add_zero] using ht

/-- All ten reads of a literal CCZ are consecutive in the correct
stage order. -/
theorem targetReadRound_ccz (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
    (a b c : Fin (ambientWidth C.n (targetTicketBits lam C))) (s : Fin 10)
    (h : (compiledTargetWord lam C)[i] = .ccz a b c) :
    (targetReadRounds lam C)[targetReadGateStart lam C i.val+s.val]? = some (.ccz i.val s) := by
  have ht := targetReadRound_gate lam C i s.val (by
    rw [h]
    change s.val < (List.ofFn (TargetReadRound.ccz i.val)).length
    simpa only [List.length_ofFn] using s.isLt)
  rw [h] at ht
  rw [ht]
  change (List.ofFn (TargetReadRound.ccz i.val))[s.val]? = _
  rw [List.getElem?_ofFn,dif_pos s.isLt]

/-- Terminal measurements occur after all target gates, keeping the
logical output order even when physical packet addresses have changed. -/
theorem targetReadRound_terminal (lam : ℕ) (C : TargetCircuit) (i : Fin (targetTerminalWires lam C).length) :
    (targetReadRounds lam C)[targetReadGateStart lam C (compiledTargetWord lam C).length+i.val]? = some (.terminalZ i.val) := by
  let before := targetReadGatePrefix lam C (compiledTargetWord lam C).length
  change (before ++ (List.range (targetTerminalWires lam C).length).map TargetReadRound.terminalZ)[before.length+i.val]? = _
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa only [List.length_range] using i.isLt),List.getElem_range]
  rfl

/-- The native reply windows of successive logical instructions are
chronological and never overlap. -/
theorem targetReadGateStart_mono (lam : ℕ) (C : TargetCircuit) : Monotone (targetReadGateStart lam C) := by
  intro i j h
  have hRange : List.range j = List.range i ++ (List.range (j-i)).map (i+·) := by
    conv_lhs => rw [show j = i+(j-i) by omega]
    exact List.range_add
  unfold targetReadGateStart targetReadGatePrefix
  rw [hRange,List.flatMap_append,List.length_append]
  exact Nat.le_add_right ..

/-- The completed target gate consumes exactly one H read or all ten
CCZ stages before the next gate's absolute read window begins. -/
theorem targetReadGateStart_succ (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length) :
    targetReadGateStart lam C (i.val+1) = targetReadGateStart lam C i.val +
      (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length := by
  let tags := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  let step (j : ℕ) := TargetReadRound.gateRounds (tags.getD j false) j
  change ((List.range (i.val+1)).flatMap step).length =
    ((List.range i.val).flatMap step).length + _
  rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_singleton]
  have hTag : i.val < tags.length := by simpa only [tags,List.length_map] using i.isLt
  unfold step
  rw [List.getD_eq_getElem _ _ hTag,List.getElem_map]
  rfl

theorem targetReadRounds_length_eq (lam : ℕ) (C : TargetCircuit) :
    (targetReadRounds lam C).length = targetReadGateStart lam C (compiledTargetWord lam C).length+
      (targetTerminalWires lam C).length := by
  simp only [targetReadRounds,targetReadGateStart,List.length_append,List.length_map,List.length_range]

/-- Every nonterminal native descriptor names an original compiled
logical gate. -/
theorem targetReadRounds_gateIndex_lt (lam : ℕ) (C : TargetCircuit) (round : TargetReadRound)
    (h : round ∈ targetReadRounds lam C) :
    match round with
    | .hadamard i | .ccz i _ => i < (compiledTargetWord lam C).length
    | .terminalZ _ => True := by
  rw [targetReadRounds,List.mem_append] at h
  rcases h with h | h
  · obtain ⟨i,hi,hRound⟩ := List.mem_flatMap.mp h
    have hLt := List.mem_range.mp hi
    cases ht : ((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD i false with
    | false =>
      change round ∈ TargetReadRound.gateRounds (((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD i false) i at hRound
      rw [ht,TargetReadRound.gateRounds_hadamard,List.mem_singleton] at hRound
      subst round
      exact hLt
    | true =>
      change round ∈ TargetReadRound.gateRounds (((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD i false) i at hRound
      rw [ht,TargetReadRound.gateRounds_ccz] at hRound
      obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hRound
      exact hLt
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    trivial

private def targetReadGateIndex : TargetReadRound → Option ℕ
  | .hadamard i | .ccz i _ => some i
  | .terminalZ _ => none

private theorem targetReadGateIndex_of_mem (tag : Bool) (i : ℕ) (r : TargetReadRound)
    (hr : r ∈ TargetReadRound.gateRounds tag i) : targetReadGateIndex r = some i := by
  cases tag
  · rw [TargetReadRound.gateRounds_hadamard,List.mem_singleton] at hr
    subst r
    rfl
  · rw [TargetReadRound.gateRounds_ccz] at hr
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hr
    rfl

/-- Every native target descriptor has a unique chronological index. -/
theorem targetReadRounds_nodup (lam : ℕ) (C : TargetCircuit) : (targetReadRounds lam C).Nodup := by
  let tags := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  let width := (compiledTargetWord lam C).length
  let outputs := (targetTerminalWires lam C).length
  let step (i : ℕ) := TargetReadRound.gateRounds (tags.getD i false) i
  change ((List.range width).flatMap step ++ (List.range outputs).map TargetReadRound.terminalZ).Nodup
  rw [List.nodup_append]
  refine ⟨List.nodup_flatMap.mpr ⟨?_,?_⟩,List.Nodup.map (fun a b e => TargetReadRound.terminalZ.inj e) List.nodup_range,?_⟩
  · intro i _
    unfold step
    cases tags.getD i false
    · simp
    · rw [TargetReadRound.gateRounds_ccz]
      exact List.nodup_ofFn_ofInjective (fun a b h => (TargetReadRound.ccz.inj h).2)
  · apply List.nodup_range.imp
    intro a b h
    apply List.disjoint_left.mpr
    intro r ha hb
    exact h (Option.some.inj ((targetReadGateIndex_of_mem _ _ _ ha).symm.trans (targetReadGateIndex_of_mem _ _ _ hb)))
  · intro r hGate terminal hTerminal he
    subst terminal
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hGate
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hTerminal
    have h := targetReadGateIndex_of_mem _ i _ hi
    contradiction

/-- Recover the exact logical instruction and native read stage from
any actual target suffix position. -/
theorem targetReadRound_cases_at (lam : ℕ) (C : TargetCircuit) (r : Fin (targetReadRounds lam C).length) :
    (∃ (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C))),
      (compiledTargetWord lam C)[i] = .h q ∧ r.val = targetReadGateStart lam C i.val ∧
      (targetReadRounds lam C)[r] = .hadamard i.val) ∨
    (∃ (i : Fin (compiledTargetWord lam C).length) (a b c : Fin (ambientWidth C.n (targetTicketBits lam C))) (s : Fin 10),
      (compiledTargetWord lam C)[i] = .ccz a b c ∧ r.val = targetReadGateStart lam C i.val+s.val ∧
      (targetReadRounds lam C)[r] = .ccz i.val s) ∨
    (∃ out : Fin (targetTerminalWires lam C).length,
      r.val = targetReadGateStart lam C (compiledTargetWord lam C).length+out.val ∧
      (targetReadRounds lam C)[r] = .terminalZ out.val) := by
  let descriptor := (targetReadRounds lam C)[r]
  have hMem : descriptor ∈ targetReadRounds lam C := List.getElem_mem r.isLt
  have hPosition (j : ℕ) (hj : (targetReadRounds lam C)[j]? = some descriptor) : r.val = j := by
    obtain ⟨hj',he⟩ := List.getElem?_eq_some_iff.mp hj
    exact (targetReadRounds_nodup lam C).getElem_inj_iff.mp he.symm
  rw [targetReadRounds,List.mem_append] at hMem
  rcases hMem with h | h
  · obtain ⟨j,hj,hDesc⟩ := List.mem_flatMap.mp h
    let i : Fin (compiledTargetWord lam C).length := ⟨j,List.mem_range.mp hj⟩
    have hTag : (((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD j false) =
        PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] := by
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
      rfl
    change descriptor ∈ TargetReadRound.gateRounds (((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD j false) j at hDesc
    rw [hTag] at hDesc
    cases hGate : (compiledTargetWord lam C)[i] with
    | h q =>
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.mem_singleton] at hDesc
      refine Or.inl ⟨i,q,hGate,?_,hDesc⟩
      apply hPosition
      rw [hDesc]
      exact targetReadRound_hadamard lam C i q hGate
    | ccz a b c =>
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz] at hDesc
      obtain ⟨s,hs⟩ := List.mem_ofFn.mp hDesc
      refine Or.inr (Or.inl ⟨i,a,b,c,s,hGate,?_,hs.symm⟩)
      apply hPosition
      rw [← hs]
      exact targetReadRound_ccz lam C i a b c s hGate
  · obtain ⟨j,hj,hDesc⟩ := List.mem_map.mp h
    let out : Fin (targetTerminalWires lam C).length := ⟨j,List.mem_range.mp hj⟩
    refine Or.inr (Or.inr ⟨out,?_,hDesc.symm⟩)
    apply hPosition
    rw [← hDesc]
    exact targetReadRound_terminal lam C out

private theorem const_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

private theorem keep_polytime : PolyTimeComputable (id : Str → Str) := by
  have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
    funext w
    simp [StringTransducers.rewriteBits,List.flatMap_singleton']
  exact he ▸ StringTransducers.rewriteBits_polytime ..

private theorem framedArity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ fields : List Str, f (tup fields) = unary fields.length := by
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (const_polytime [true])
  refine ⟨f,hf,?_⟩
  intro fields
  rw [h]
  induction fields with
  | nil => rfl
  | cons a fields ih =>
    rw [List.flatMap_cons,ih]
    rfl

private theorem emitGateRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (i : ℕ) (tag : Bool),
      f (tup [unary tag.toNat,unary i]) = tup ((TargetReadRound.gateRounds tag i).map TargetReadRound.code) := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let h (w : Str) := selfDelim (tup [unary 0,pair 1 w,unary 0])
  have hh : PolyTimeComputable h := StringTransducers.selfDelim_polytime.comp
    (tuple_polytime [(fun _ => unary 0),pair 1,(fun _ => unary 0)] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl
      all_goals first | exact hPair 1 | exact const_polytime _))
  let c (s : Fin 10) (w : Str) := tup [unary 1,pair 1 w,unary s.val]
  have hc (s : Fin 10) : PolyTimeComputable (c s) := by
    apply tuple_polytime [(fun _ => unary 1),pair 1,(fun _ => unary s.val)]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hPair 1 | exact const_polytime _
  let many (w : Str) := tup ((List.ofFn c).map fun f => f w)
  have hMany : PolyTimeComputable many := by
    apply tuple_polytime (List.ofFn c)
    intro f hf
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hf
    exact hc s
  refine ⟨fun w => lookup (tup [pair 0 w,tup [h w,many w]]),hLookup.comp ((hPair 0).tup2 (hh.tup2 hMany)),?_⟩
  intro i tag
  let w := tup [unary tag.toNat,unary i]
  have hw : pair 1 w = unary i := hP 1 ![unary tag.toNat,unary i]
  have hH : h w = tup [TargetReadRound.code (.hadamard i)] := by simp [h,hw,TargetReadRound.code,tup]
  have hC : many w = tup ((List.ofFn (TargetReadRound.ccz i)).map TargetReadRound.code) := by
    simp only [many,List.map_ofFn,Function.comp_def,c,hw,TargetReadRound.code]
  change lookup (tup [pair 0 w,tup [h w,many w]]) = _
  rw [show pair 0 w = unary tag.toNat from hP 0 ![unary tag.toNat,unary i],hH,hC]
  cases tag with
  | false =>
    change lookup (tup [unary 0,tup [tup [TargetReadRound.code (.hadamard i)],_]]) = _
    rw [hl _ 0 (by simp)]
    rfl
  | true =>
    change lookup (tup [unary 1,tup [tup [TargetReadRound.code (.hadamard i)],_]]) = _
    rw [hl _ 1 (by simp)]
    rfl

private theorem gateRoundRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ tags : Str,
      f tags = tup (((List.range tags.length).flatMap fun i =>
        TargetReadRound.gateRounds (tags.getD i false) i).map TargetReadRound.code) := by
  obtain ⟨emit,hEmit,he⟩ := emitGateRounds_polytime
  obtain ⟨bit,hBit,hb⟩ := rawBitSlice_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let read (w : Str) := bit (tup [pair 0 w,pair 1 w,unary 1])
  have hRead : PolyTimeComputable read := by
    apply hBit.comp
    apply tuple_polytime [pair 0,pair 1,(fun _ => unary 1)]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hPair _ | exact const_polytime _
  let code (w : Str) := unary (w.head?.getD false).toNat
  obtain ⟨selector,hSelector,hs⟩ := FiniteStateReadout.bounded_polytime 1 code
  let one (w : Str) := emit (tup [selector (read w),pair 1 w])
  have hOne : PolyTimeComputable one := hEmit.comp ((hSelector.comp hRead).tup2 (hPair 1))
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨fun w => loop (tup [w,unary w.length]),hLoop.comp (keep_polytime.tup2 unaryLength_polytime),?_⟩
  intro tags
  change loop (tup [tags,unary tags.length]) = _
  rw [hl]
  have hi (i : ℕ) (hm : i ∈ List.range tags.length) :
      one (tup [tags,unary i]) = tup ((TargetReadRound.gateRounds (tags.getD i false) i).map TargetReadRound.code) := by
    have hLt := List.mem_range.mp hm
    let w := tup [tags,unary i]
    have hIndex : pair 1 w = unary i := hP 1 ![tags,unary i]
    have hRead' : read w = [tags.getD i false] := by
      change bit (tup [pair 0 w,pair 1 w,unary 1]) = _
      rw [show pair 0 w = tags from hP 0 ![tags,unary i],hIndex,hb _ _ _ (by omega)]
      rw [List.getD_eq_getElem _ _ hLt,List.drop_eq_getElem_cons hLt]
      rfl
    change emit (tup [selector (read w),pair 1 w]) = _
    rw [hRead',hIndex,hs _ (by simp)]
    exact he i (tags.getD i false)
  rw [List.flatMap_congr hi]
  simp only [tup,List.map_flatMap,List.flatMap_assoc]

private theorem terminalRoundRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ), f (unary n) = tup ((List.range n).map (TargetReadRound.code ∘ TargetReadRound.terminalZ)) := by
  obtain ⟨index,hIndex,hi⟩ := tupField_polytime (1 : Fin 2)
  let row (w : Str) := selfDelim (tup [unary 2,index w,unary 0])
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (tuple_polytime [(fun _ => unary 2),index,(fun _ => unary 0)] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl
      all_goals first | exact hIndex | exact const_polytime _))
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨fun w => loop (tup [[],w]),hLoop.comp ((const_polytime []).tup2 keep_polytime),?_⟩
  intro n
  change loop (tup [[],unary n]) = _
  rw [hl]
  have hAt (i : ℕ) : index (tup [[],unary i]) = unary i := hi ![[],unary i]
  rw [show tup ((List.range n).map (TargetReadRound.code ∘ TargetReadRound.terminalZ)) =
    (List.range n).flatMap (fun i => selfDelim (TargetReadRound.code (.terminalZ i))) by
    simp only [tup,List.flatMap_map,Function.comp_def]]
  simp only [row,hAt,TargetReadRound.code]

/-- Emit the entire chronological target command schedule from the
original public input in uniform polynomial time. -/
theorem targetReadRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = tup ((targetReadRounds lam C).map TargetReadRound.code) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨gates,hGates,hg⟩ := gateRoundRecords_polytime
  obtain ⟨outputs,hOutputs,ho⟩ := targetTerminalWires_polytime
  obtain ⟨arity,hArity,ha⟩ := framedArity_polytime
  obtain ⟨reads,hReads,hr⟩ := terminalRoundRecords_polytime
  refine ⟨fun w => gates (tags (compile w)) ++ reads (arity (outputs w)),
    (hGates.comp (hTags.comp hCompile)).append (hReads.comp (hArity.comp hOutputs)),?_⟩
  intro lam C
  change gates (tags (compile (commonInput lam C))) ++ reads (arity (outputs (commonInput lam C))) = _
  rw [hc,ht,hg,ho,wireList,ha,List.length_map,hr]
  simp only [targetReadRounds,targetReadGatePrefix,List.map_append,tup,List.flatMap_append,List.map_map,List.length_map]

/-- Extract the next target stage after the same fixed chronological
prefix; the supplied index is relative to the first target round. -/
theorem targetReadRoundAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (targetReadRounds lam C).length),
      f (tup [commonInput lam C,unary i.val]) = (targetReadRounds lam C)[i].code := by
  obtain ⟨schedule,hSchedule,hs⟩ := targetReadRounds_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => lookup (tup [pair 1 w,schedule (pair 0 w)]),hLookup.comp ((hPair 1).tup2 (hSchedule.comp (hPair 0))),?_⟩
  intro lam C i
  let x := commonInput lam C
  let w := tup [x,unary i.val]
  change lookup (tup [pair 1 w,schedule (pair 0 w)]) = _
  rw [show pair 1 w = unary i.val from hP 1 ![x,unary i.val],show pair 0 w = x from hP 0 ![x,unary i.val],hs,
    hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
  rfl

/-- The public number of chronological rounds in this target suffix. -/
theorem targetReadRoundCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (targetReadRounds lam C).length := by
  obtain ⟨schedule,hSchedule,hs⟩ := targetReadRounds_polytime
  obtain ⟨arity,hArity,ha⟩ := framedArity_polytime
  refine ⟨arity ∘ schedule,hArity.comp hSchedule,?_⟩
  intro lam C
  change arity (schedule (commonInput lam C)) = _
  rw [hs,ha,List.length_map]

/-- Recover a gate's chronological start to replay its complete
feedback directly from the clipped verifier transcript. -/
theorem targetReadGateStart_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C i, i ≤ (compiledTargetWord lam C).length →
      f (tup [commonInput lam C,unary i]) = unary (targetReadGateStart lam C i) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨gates,hGates,hg⟩ := gateRoundRecords_polytime
  obtain ⟨arity,hArity,ha⟩ := framedArity_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let compiledTags := tags ∘ compile ∘ pair 0
  have hCompiledTags : PolyTimeComputable compiledTags := hTags.comp (hCompile.comp (hPair 0))
  let args (w : Str) := tup [compiledTags w,unary 0,pair 1 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [compiledTags,(fun _ => unary 0),pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCompiledTags
    · exact const_polytime _
    · exact hPair 1
  refine ⟨arity ∘ gates ∘ slice ∘ args,hArity.comp (hGates.comp (hSlice.comp hArgs)),?_⟩
  intro lam C i hi
  let x := commonInput lam C
  let w := tup [x,unary i]
  let bits := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  have hBits : compiledTags w = bits := by
    change tags (compile (pair 0 w)) = _
    rw [show pair 0 w = x from hP 0 ![x,unary i],show compile x = PhysicalEmitter.encodeWord (compiledTargetWord lam C) from hc lam C,ht]
  have hI : i ≤ bits.length := by simpa only [bits,List.length_map] using hi
  change arity (gates (slice (tup [compiledTags w,unary 0,pair 1 w]))) = _
  rw [hBits,show pair 1 w = unary i from hP 1 ![x,unary i],hs bits 0 i (by simpa only [Nat.zero_add] using hI),
    List.drop_zero,hg,ha,List.length_map,List.length_take,Nat.min_eq_left hI]
  apply congrArg unary
  change ((List.range i).flatMap fun j => TargetReadRound.gateRounds ((bits.take i).getD j false) j).length =
    ((List.range i).flatMap fun j => TargetReadRound.gateRounds (bits.getD j false) j).length
  apply congrArg List.length
  apply List.flatMap_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hTake : j < (bits.take i).length := by rwa [List.length_take,Nat.min_eq_left hI]
  rw [List.getD_eq_getElem _ _ hTake,List.getD_eq_getElem _ _ (hj'.trans_le hI),List.getElem_take]

end QSampVerif
