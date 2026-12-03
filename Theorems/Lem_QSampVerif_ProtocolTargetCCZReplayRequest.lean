import Theorems.Lem_QSampVerif_ProtocolTargetCCZReplyRequest
import Theorems.Lem_QSampVerif_ProtocolCCZChronologicalReplay

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Pack the fixed target injection inputs once. Each replay record
provides the literal chronological stage and its original raw reply. -/
def targetCCZReplayRequestContext (header incoming fallbacks width permutation orders : Str) : Str :=
  tup [header,incoming,fallbacks,width,permutation,orders]

private theorem constantWord_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Apply the exact normalized native use machine to the corresponding
chronological replay record. Stages outside the ten-cut injection have a
defined rejection result. -/
theorem targetCCZReplayRequest_polytime {request machine : Str → Str}
    (hRequest : PolyTimeComputable request) (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (header incoming fallbacks width permutation orders : Str) (r : ℕ) (raw state : Str),
        f (tup [verifierReplayRecord (targetCCZReplayRequestContext header incoming fallbacks width permutation orders)
          r raw,state]) =
          if r < 10 then machine (request (tup [unary r,tup [header,incoming,fallbacks,width,permutation,raw,orders,state]]))
          else [false] := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose record hRecord hR using (fun j : Fin 3 => tupField_polytime j)
  choose context hContext hC using (fun j : Fin 6 => tupField_polytime j)
  obtain ⟨less,hLess,hl⟩ := ifLt (argument (0 : Fin 1)) (constant 10) (constant 1) (constant 0)
  obtain ⟨lookup,hLookup,hlk⟩ := unaryTupleLookup_polytime
  let item j := record j ∘ pair 0
  have hItem (j : Fin 3) : PolyTimeComputable (item j) := (hRecord j).comp (hPair 0)
  let cell j := context j ∘ item 0
  have hCell (j : Fin 6) : PolyTimeComputable (cell j) := (hContext j).comp (hItem 0)
  let ctxFields := [cell 0,cell 1,cell 2,cell 3,cell 4,item 2,cell 5,pair 1]
  let ctx (w : Str) := tup (ctxFields.map fun f => f w)
  have hCtx : PolyTimeComputable ctx := by
    apply tuple_polytime ctxFields
    intro f hf
    simp only [ctxFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hCell _ | exact hItem _ | exact hPair _
  let execute (w : Str) := machine (request (tup [item 1 w,ctx w]))
  have hExecute : PolyTimeComputable execute := hMachine.comp (hRequest.comp ((hItem 1).tup2 hCtx))
  let selector := less ∘ selfDelim ∘ item 1
  have hSelector : PolyTimeComputable selector := hLess.comp (StringTransducers.selfDelim_polytime.comp (hItem 1))
  refine ⟨fun w => lookup (tup [selector w,tup [[false],execute w]]),
    hLookup.comp (hSelector.tup2 ((constantWord_polytime [false]).tup2 hExecute)),?_⟩
  intro header incoming fallbacks width perm orders r raw state
  let b : Fin 6 → Str := ![header,incoming,fallbacks,width,perm,orders]
  let d : Fin 3 → Str := ![tup (List.ofFn b),unary r,raw]
  let w := tup [tup (List.ofFn d),state]
  have hD (j : Fin 3) : item j w = d j := (congrArg (record j) (hP 0 ![tup (List.ofFn d),state])).trans (hR j d)
  have hB (j : Fin 6) : cell j w = b j := (congrArg (context j) (hD 0)).trans (hC j b)
  have hSelect : selector w = unary (if r < 10 then 1 else 0) := by
    change less (selfDelim (item 1 w)) = _
    rw [show item 1 w = unary r from hD 1]
    by_cases h : r < 10 <;> simpa [UnaryTupleArithmetic.input,tup,h] using hl ![r]
  have hExec : execute w = machine (request (tup [unary r,tup [header,incoming,fallbacks,width,perm,raw,orders,state]])) := by
    change machine (request (tup [item 1 w,tup [cell 0 w,cell 1 w,cell 2 w,cell 3 w,cell 4 w,item 2 w,cell 5 w,pair 1 w]])) = _
    rw [hD 1,hB,hB,hB,hB,hB,hD 2,hB,show pair 1 w = state from hP 1 ![tup (List.ofFn d),state]]
    rfl
  change lookup (tup [selector w,tup [[false],execute w]]) = _
  rw [hSelect,hExec]
  by_cases h : r < 10
  · rw [if_pos h,if_pos h,hlk _ 1 (by simp)]
    rfl
  · rw [if_neg h,if_neg h,hlk _ 0 (by simp)]
    rfl

end QSampVerif
