import Theorems.Lem_QSampVerif_ProtocolTargetRoundSchedule
import Theorems.Lem_QSampVerif_ProtocolCCZSharedPrefix

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The target suffix starts after the original preparation, four-way
checks, gadget decoration, and Section 10 distillation rounds. -/
def protocolThroughTargetRounds (lam : ℕ) (C : TargetCircuit) : ℕ :=
  protocolThroughCCZRounds lam C+(targetReadRounds lam C).length

/-- Literal full protocol horizon through the final Z read. -/
theorem protocolThroughTargetRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolThroughTargetRounds lam C) := by
  obtain ⟨start,hStart,hs⟩ := protocolThroughCCZRounds_polytime
  obtain ⟨suffix,hSuffix,ht⟩ := targetReadRoundCount_polytime
  refine ⟨fun w => start w ++ suffix w,hStart.append hSuffix,?_⟩
  intro lam C
  change start (commonInput lam C) ++ suffix (commonInput lam C) = _
  rw [hs,ht]
  exact (List.replicate_add _ _ true).symm

/-- The actual verifier round number selects the same stage as its
relative target suffix index. -/
theorem protocolTargetReadRoundAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (targetReadRounds lam C).length),
      f (tup [commonInput lam C,unary (protocolThroughCCZRounds lam C+i.val)]) =
        (targetReadRounds lam C)[i].code := by
  obtain ⟨start,hStart,hs⟩ := protocolThroughCCZRounds_polytime
  obtain ⟨select,hSelect,h⟩ := targetReadRoundAt_polytime
  obtain ⟨subtract,hSubtract,hSub⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let index (w : Str) := subtract (tup [pair 1 w,start (pair 0 w)])
  have hIndex : PolyTimeComputable index := hSubtract.comp ((hPair 1).tup2 (hStart.comp (hPair 0)))
  refine ⟨fun w => select (tup [pair 0 w,index w]),hSelect.comp ((hPair 0).tup2 hIndex),?_⟩
  intro lam C i
  let x := commonInput lam C
  let base := protocolThroughCCZRounds lam C
  let w := tup [x,unary (base+i.val)]
  have hx : pair 0 w = x := hP 0 ![x,unary (base+i.val)]
  have hi : pair 1 w = unary (base+i.val) := hP 1 ![x,unary (base+i.val)]
  have hIndex' : index w = unary i.val := by
    change subtract (tup [pair 1 w,start (pair 0 w)]) = _
    rw [hi,hx,show start x = unary base from hs lam C]
    have ht := hSub ![base+i.val,base]
    change subtract (tup [unary (base+i.val),unary base]) = unary (base+i.val-base) at ht
    simpa only [Nat.add_sub_cancel_left] using ht
  change select (tup [pair 0 w,index w]) = _
  rw [hx,hIndex']
  exact h lam C i

namespace TargetReadRound

/-- The common callback arguments retain the original instruction or
output index and the chronological native stage. -/
def callbackInput (round : TargetReadRound) (context : Str) : Str :=
  match round with
  | .hadamard i | .terminalZ i => tup [unary i,unary 0,context]
  | .ccz i stage => tup [unary i,unary stage.val,context]

def dispatch (hadamard ccz read : Str → Str) (round : TargetReadRound) (context : Str) : Str :=
  match round with
  | .hadamard _ => hadamard (round.callbackInput context)
  | .ccz .. => ccz (round.callbackInput context)
  | .terminalZ _ => read (round.callbackInput context)

/-- The callback dispatcher exposes the same literal stage descriptor to
public commands or private transcript replay. -/
theorem dispatch_polytime {hadamard ccz read : Str → Str} (hH : PolyTimeComputable hadamard)
    (hC : PolyTimeComputable ccz) (hZ : PolyTimeComputable read) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ round context, f (tup [round.code,context]) = dispatch hadamard ccz read round context := by
  obtain ⟨select,hSelect,hs⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let value (j : Fin 3) := field j ∘ pair 0
  have hValue (j : Fin 3) : PolyTimeComputable (value j) := (hField j).comp (hPair 0)
  let args (w : Str) := tup [value 1 w,value 2 w,pair 1 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [value 1,value 2,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hValue _ | exact hPair _
  let table (w : Str) := tup [hadamard (args w),ccz (args w),read (args w)]
  have hTable : PolyTimeComputable table := by
    apply tuple_polytime [hadamard ∘ args,ccz ∘ args,read ∘ args]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hH.comp hArgs | exact hC.comp hArgs | exact hZ.comp hArgs
  refine ⟨fun w => select (tup [value 0 w,table w]),hSelect.comp ((hValue 0).tup2 hTable),?_⟩
  have hEval (code : Fin 3 → Str) (context : Str) :
      let w := tup [tup (List.ofFn code),context]
      value 0 w = code 0 ∧ args w = tup [code 1,code 2,context] := by
    intro w
    have hw : pair 0 w = tup (List.ofFn code) := hP 0 ![tup (List.ofFn code),context]
    have ht : pair 1 w = context := hP 1 ![tup (List.ofFn code),context]
    have hv (j : Fin 3) : value j w = code j := (congrArg (field j) hw).trans (hF j code)
    exact ⟨hv 0,by change tup [value 1 w,value 2 w,pair 1 w] = _; rw [hv,hv,ht]⟩
  intro round context
  let w := tup [round.code,context]
  change select (tup [value 0 w,tup [hadamard (args w),ccz (args w),read (args w)]]) = _
  cases round with
  | hadamard i =>
    have h' := hEval ![unary 0,unary i,unary 0] context
    rw [show value 0 w = unary 0 from h'.1,show args w = tup [unary i,unary 0,context] from h'.2,hs _ 0 (by simp)]
    rfl
  | ccz i stage =>
    have h' := hEval ![unary 1,unary i,unary stage.val] context
    rw [show value 0 w = unary 1 from h'.1,show args w = tup [unary i,unary stage.val,context] from h'.2,hs _ 1 (by simp)]
    rfl
  | terminalZ i =>
    have h' := hEval ![unary 2,unary i,unary 0] context
    rw [show value 0 w = unary 2 from h'.1,show args w = tup [unary i,unary 0,context] from h'.2,hs _ 2 (by simp)]
    rfl

end TargetReadRound

end QSampVerif
