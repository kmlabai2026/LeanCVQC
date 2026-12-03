import Theorems.Lem_QSampVerif_ProtocolFourDistillationReply
import Theorems.Lem_QSampVerif_VerifierMonitoredSuffix

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def FourRosterSendSpec (context bounds command f : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (round depth v ambient gates reports : ℕ)
    (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str),
    let view := V.view x tape tr
    context view = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    f (tup [view,unary round]) =
      command (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
        unary gates,unary reports,tup roster])

/-- Dispatch a command from the original clipped view and the current
local round. The private permutation and endpoint order remain in the
controller's context, and the public compiler gets the selected wires. -/
theorem fourDistillationSendFromView_polytime {context bounds command : Str → Str}
    (hContext : PolyTimeComputable context) (hBounds : PolyTimeComputable bounds)
    (hCommand : PolyTimeComputable command) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      FourRosterSendSpec context bounds command f := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose number hNumber hN using (fun j : Fin 3 => tupField_polytime j)
  let data (j : Fin 6) := field j ∘ context ∘ pair 0
  have hData (j : Fin 6) : PolyTimeComputable (data j) := (hField j).comp (hContext.comp (hPair 0))
  let limits := bounds ∘ number 0 ∘ pair 0
  have hLimits : PolyTimeComputable limits := hBounds.comp ((hNumber 0).comp (hPair 0))
  let bound (j : Fin 3) := number j ∘ limits
  have hBound (j : Fin 3) : PolyTimeComputable (bound j) := (hNumber j).comp hLimits
  let fs := [data 0,data 1,pair 1,data 2,bound 0,bound 1,bound 2,data 3]
  refine ⟨fun w => command (tup (fs.map fun f => f w)),hCommand.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hData 0
    · exact hData 1
    · exact hPair 1
    · exact hData 2
    · exact hBound 0
    · exact hBound 1
    · exact hBound 2
    · exact hData 3
  intro V x tape tr r depth v ambient gates reports jobs roster perm order view hCtx hLimits'
  let w := tup [view,unary r]
  let a : Fin 6 → Str := ![preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order]
  let lim : Fin 3 → Str := ![unary ambient,unary gates,unary reports]
  let trans := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : pair 0 w = view := hP 0 ![view,unary r]
  have h1 : pair 1 w = unary r := hP 1 ![view,unary r]
  have hD (j : Fin 6) : data j w = a j := by
    change field j (context (pair 0 w)) = _
    rw [h0,hCtx]
    exact hF j a
  have hCap : limits w = tup (List.ofFn lim) := by
    change bounds (number 0 (pair 0 w)) = _
    rw [h0,show number 0 view = x from hN 0 ![x,tape,trans]]
    exact hLimits'
  have hB (j : Fin 3) : bound j w = lim j := (congrArg (number j) hCap).trans (hN j lim)
  change command (tup [data 0 w,data 1 w,pair 1 w,data 2 w,bound 0 w,bound 1 w,bound 2 w,data 3 w]) = _
  rw [hD 0,hD 1,h1,hD 2,hB 0,hB 1,hB 2,hD 3]
  rfl

def FourRosterCheckSpec (context reply f : Str → Str) (start : Str → ℕ) : Prop :=
  ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (round : ℕ)
    (hIndex : start x+round < tr.length),
    let view := V.view x tape tr
    f (tup [view,unary round]) =
      reply (tup [context view,unary round,(tr[start x+round]'hIndex).2.take (V.msgBound x)])

/-- The verifier reads the original clipped reply at the absolute suffix
round and passes it to the native authenticated report check. -/
theorem fourDistillationCheckFromView_polytime {context reply : Str → Str} {start : Str → ℕ}
    (hContext : PolyTimeComputable context) (hReply : PolyTimeComputable reply)
    (hStart : PolyTimeComputable (fun x => unary (start x))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      FourRosterCheckSpec context reply f start := by
  obtain ⟨raw,hRaw,hr⟩ := verifierClippedReply_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  let first (w : Str) := unary (start (common (pair 0 w)))
  have hFirst : PolyTimeComputable first := hStart.comp (hCommon.comp (hPair 0))
  let absolute (w : Str) := first w ++ pair 1 w
  have hAbsolute : PolyTimeComputable absolute := hFirst.append (hPair 1)
  let answer (w : Str) := raw (tup [pair 0 w,absolute w])
  have hAnswer : PolyTimeComputable answer := hRaw.comp ((hPair 0).tup2 hAbsolute)
  let fs := [context ∘ pair 0,pair 1,answer]
  refine ⟨fun w => reply (tup (fs.map fun f => f w)),hReply.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hContext.comp (hPair 0)
    · exact hPair 1
    · exact hAnswer
  intro V x tape tr round hIndex view
  let w := tup [view,unary round]
  let trans := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : pair 0 w = view := hP 0 ![view,unary round]
  have h1 : pair 1 w = unary round := hP 1 ![view,unary round]
  have hAbsolute' : absolute w = unary (start x+round) := by
    change unary (start (common (pair 0 w))) ++ pair 1 w = _
    rw [h0,h1,show common view = x from hc ![x,tape,trans]]
    exact (List.replicate_add (start x) round true).symm
  have hAnswer' : answer w = tr[start x+round].2.take (V.msgBound x) := by
    change raw (tup [pair 0 w,absolute w]) = _
    rw [h0,hAbsolute']
    exact hr V x tape tr ⟨start x+round,hIndex⟩
  change reply (tup [context (pair 0 w),pair 1 w,answer w]) = _
  rw [h0,h1,hAnswer']

end QSampVerif
