import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalDispatch
import Theorems.Lem_QSampVerif_ProtocolFourDistillationSizes
import Theorems.Lem_QSampVerif_ProtocolFourDistillationCallbacks

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Use the original verifier view in both chronological stages. The second
stage's callback receives its own local index. -/
theorem switchVerifierStage_polytime {count early late : Str → Str}
    (hCount : PolyTimeComputable count) (hEarly : PolyTimeComputable early) (hLate : PolyTimeComputable late) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (V : ClassicalVerifier) (x tape : Str)
      (tr : List (Str × Str)) (n i : ℕ), count x = unary n →
        let w := V.view x tape tr
        f (tup [w,unary i]) = if i < n then early (tup [w,unary i]) else late (tup [w,unary (i-n)]) := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨select,hSelect,hs⟩ := unaryTupleLookup_polytime
  obtain ⟨stage,hStage,ht⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  obtain ⟨subIndex,hSub,hd⟩ := sub (argument (0 : Fin 2)) (argument 1)
  let limit := count ∘ common ∘ pair 0
  have hLimit : PolyTimeComputable limit := hCount.comp (hCommon.comp (hPair 0))
  let params (w : Str) := tup [pair 1 w,limit w]
  have hParams : PolyTimeComputable params := (hPair 1).tup2 hLimit
  let other (w : Str) := late (tup [pair 0 w,subIndex (params w)])
  have hOther : PolyTimeComputable other := hLate.comp ((hPair 0).tup2 (hSub.comp hParams))
  let choice (w : Str) := tup [early w,other w]
  have hChoice : PolyTimeComputable choice := hEarly.tup2 hOther
  refine ⟨fun w => select (tup [stage (params w),choice w]),hSelect.comp ((hStage.comp hParams).tup2 hChoice),?_⟩
  intro V x tape tr n i hCount' view
  let w := tup [view,unary i]
  let log := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : pair 0 w = view := hP 0 ![view,unary i]
  have h1 : pair 1 w = unary i := hP 1 ![view,unary i]
  have hLimit' : limit w = unary n := by
    change count (common (pair 0 w)) = _
    rw [h0,show common view = x from hc ![x,tape,log],hCount']
  have hParams' : params w = input ![i,n] := by
    change tup [pair 1 w,limit w] = _
    rw [h1,hLimit']
    rfl
  have hOther' : other w = late (tup [view,unary (i-n)]) := by
    change late (tup [pair 0 w,subIndex (params w)]) = _
    rw [h0,hParams',hd]
    rfl
  change select (tup [stage (params w),tup [early w,other w]]) = _
  rw [hParams',ht,hOther']
  change select (tup [unary (if i < n then 0 else 1),tup [early w,late (tup [view,unary (i-n)])]]) = _
  split <;> exact hs _ _ (by simp)

/-- The only command data read from the verifier's accepted preparation
context is the public wire field of the selected original roster record. -/
theorem gadgetTerminalSendFromView_polytime {context bounds command : Str → Str}
    (hContext : PolyTimeComputable context) (hBounds : PolyTimeComputable bounds)
    (hCommand : PolyTimeComputable command) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str))
      (depth v ambient gates reports : ℕ) (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str)
      (i : Fin (gadgetTerminalJobIndices jobs).length),
      let view := V.view x tape tr
      let job := (gadgetTerminalJobIndices jobs)[i]
      ∀ h : job < roster.length,
        context view = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
        bounds x = tup [unary ambient,unary gates,unary reports] →
        f (tup [view,unary i.val]) =
          command (tup [unary ambient,unary gates,unary reports,unary (7^v),roster[job]'h]) := by
  obtain ⟨lookup,hLookup,hl⟩ := gadgetTerminalRosterRecord_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose number hNumber hN using (fun j : Fin 3 => tupField_polytime j)
  let contextField (j : Fin 6) := field j ∘ context ∘ pair 0
  have hCtx (j : Fin 6) : PolyTimeComputable (contextField j) := (hField j).comp (hContext.comp (hPair 0))
  let limits := bounds ∘ number 0 ∘ pair 0
  have hLimits : PolyTimeComputable limits := hBounds.comp ((hNumber 0).comp (hPair 0))
  let bound (j : Fin 3) := number j ∘ limits
  have hBound (j : Fin 3) : PolyTimeComputable (bound j) := (hNumber j).comp hLimits
  let bank (w : Str) := lookup (tup [contextField 0 w,pair 1 w,contextField 3 w])
  have hBank : PolyTimeComputable bank := by
    apply hLookup.comp
    apply tuple_polytime [contextField 0,pair 1,contextField 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    all_goals first | exact hCtx _ | exact hPair _
  let fs := [bound 0,bound 1,bound 2,contextField 2,bank]
  refine ⟨fun w => command (tup (fs.map fun g => g w)),hCommand.comp (tuple_polytime fs ?_),?_⟩
  · intro g hg
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hBound _ | exact hCtx _ | exact hBank
  intro V x tape tr depth v ambient gates reports jobs roster perm order i view job h hContext' hBounds'
  let w := tup [view,unary i.val]
  let a : Fin 6 → Str := ![preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order]
  let lim : Fin 3 → Str := ![unary ambient,unary gates,unary reports]
  let log := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : pair 0 w = view := hP 0 ![view,unary i.val]
  have h1 : pair 1 w = unary i.val := hP 1 ![view,unary i.val]
  have hD (j : Fin 6) : contextField j w = a j := by
    change field j (context (pair 0 w)) = _
    rw [h0,hContext']
    exact hF j a
  have hCap : limits w = tup (List.ofFn lim) := by
    change bounds (number 0 (pair 0 w)) = _
    rw [h0,show number 0 view = x from hN 0 ![x,tape,log]]
    exact hBounds'
  have hB (j : Fin 3) : bound j w = lim j := (congrArg (number j) hCap).trans (hN j lim)
  have hBank' : bank w = roster[job]'h := by
    change lookup (tup [contextField 0 w,pair 1 w,contextField 3 w]) = _
    rw [hD 0,h1,hD 3]
    exact hl jobs roster i h
  change command (tup [bound 0 w,bound 1 w,bound 2 w,contextField 2 w,bank w]) = _
  rw [hB 0,hB 1,hB 2,hD 2,hBank']
  rfl

end QSampVerif
