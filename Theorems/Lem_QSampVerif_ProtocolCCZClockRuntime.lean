import Theorems.Lem_QSampVerif_CCZNativeGlobalClock
import Theorems.Lem_QSampVerif_ProtocolCCZStaticReplies
import Theorems.Lem_QSampVerif_VerifierStateReplay

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode UnaryTupleArithmetic

/-- Immutable data read from the original accepted preparation context.
The physical packet width and both arity powers share its original depth. -/
def cczClockReplayContext (depth v : ℕ) (jobs : List PreparationTreeKind) (roster : List Str) (perm orders : Str) : Str :=
  tup [unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,orders]

theorem nativeCCZClockSetup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth v (jobs : List PreparationTreeKind) (roster : List Str) perm orders (r : ℕ) (s : NativeCCZVerifierState),
      f (tup [cczClockReplayContext depth v jobs roster perm orders,unary r,s.code]) =
        cczGlobalClockRequest depth (3*7^v) r jobs s roster := by
  choose pair hPair hp using (fun j : Fin 3 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let context (j : Fin 8) := field j ∘ pair 0
  have hContext (j : Fin 8) : PolyTimeComputable (context j) := (hField j).comp (hPair 0)
  let parts := [context 0,context 1,context 2,context 3,pair 1,pair 2,context 4]
  refine ⟨fun w => tup (parts.map fun f => f w),tuple_polytime parts ?_,?_⟩
  · intro f hf
    simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hContext _ | exact hPair _
  intro depth v jobs roster perm orders r s
  let args : Fin 8 → Str := ![unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,orders]
  let ctx := cczClockReplayContext depth v jobs roster perm orders
  let w := tup [ctx,unary r,s.code]
  have hAt (j : Fin 8) : context j w = args j := (congrArg (field j) (hp 0 ![ctx,unary r,s.code])).trans (hF j args)
  change tup [context 0 w,context 1 w,context 2 w,context 3 w,pair 1 w,pair 2 w,context 4 w] = _
  rw [hAt,hAt,hAt,hAt,show pair 1 w = unary r from hp 1 ![ctx,unary r,s.code],
    show pair 2 w = s.code from hp 2 ![ctx,unary r,s.code],hAt]
  rfl

theorem nativeCCZClockHorizon_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth v (jobs : List PreparationTreeKind) (roster : List Str) perm orders,
      f (cczClockReplayContext depth v jobs roster perm orders) =
        unary ((cczRootJobIndices jobs).length*cczDistillationNodes depth*cczDistillationNodeRounds) := by
  obtain ⟨roots,hRoots,hr⟩ := cczPreparationJobCount_polytime
  obtain ⟨nodes,hNodes,hn⟩ := cczDistillationNodeCount_polytime
  obtain ⟨count,hCount,hc⟩ := mul (mul (argument (0 : Fin 2)) (argument 1)) (constant cczDistillationNodeRounds)
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let nroots := roots ∘ field 3
  let nnodes := nodes ∘ field 1
  have hRootCount : PolyTimeComputable nroots := hRoots.comp (hField 3)
  have hNodeCount : PolyTimeComputable nnodes := hNodes.comp (hField 1)
  refine ⟨fun w => count (tup [nroots w,nnodes w]),hCount.comp (hRootCount.tup2 hNodeCount),?_⟩
  intro depth v jobs roster perm orders
  let a : Fin 8 → Str := ![unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,orders]
  let w := tup (List.ofFn a)
  have hR : nroots w = unary (cczRootJobIndices jobs).length := by
    change roots (field 3 w) = _
    rw [show field 3 w = preparationJobsCode jobs from hF 3 a,hr,cczRootJobIndices_length]
  have hN : nnodes w = unary (cczDistillationNodes depth) := by
    change nodes (field 1 w) = _
    rw [show field 1 w = unary (14^depth) from hF 1 a,hn]
  change count (tup [nroots w,nnodes w]) = _
  rw [hR,hN]
  exact hc ![(cczRootJobIndices jobs).length,cczDistillationNodes depth]

/-- Ignore any attempted suffix state transition outside the original
public CCZ horizon. All in-range records retain the same raw reply. -/
theorem nativeCCZGuardedRecordReply_polytime {reply : Str → Str} (hReply : PolyTimeComputable reply) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth v (jobs : List PreparationTreeKind) (roster : List Str) perm orders r raw (state : Str),
      let ctx := cczClockReplayContext depth v jobs roster perm orders
      let w := tup [verifierReplayRecord ctx r raw,state]
      f w = if r < (cczRootJobIndices jobs).length*cczDistillationNodes depth*cczDistillationNodeRounds then reply w else [false] := by
  obtain ⟨horizon,hHorizon,hh⟩ := nativeCCZClockHorizon_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨select,hSelect,hs⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  obtain ⟨outer,hOuter,ho⟩ := tupField_polytime (0 : Fin 2)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let chrono := field 1 ∘ outer
  let cap := horizon ∘ field 0 ∘ outer
  have hChrono : PolyTimeComputable chrono := (hField 1).comp hOuter
  have hCap : PolyTimeComputable cap := hHorizon.comp ((hField 0).comp hOuter)
  let index (w : Str) := select (tup [chrono w,cap w])
  have hIndex : PolyTimeComputable index := hSelect.comp (hChrono.tup2 hCap)
  let no := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hNo : PolyTimeComputable no := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => lookup (tup [index w,tup [no w,reply w]]),hLookup.comp (hIndex.tup2 (hNo.tup2 hReply)),?_⟩
  intro depth v jobs roster perm orders r raw state ctx w
  let capValue := (cczRootJobIndices jobs).length*cczDistillationNodes depth*cczDistillationNodeRounds
  let record := verifierReplayRecord ctx r raw
  have h0 : outer w = record := ho ![record,state]
  have hT (j : Fin 3) : field j (outer w) = (![ctx,unary r,raw] : Fin 3 → Str) j :=
    (congrArg (field j) h0).trans (hF j ![ctx,unary r,raw])
  have hI : index w = unary (if r < capValue then 1 else 0) := by
    change select (tup [field 1 (outer w),horizon (field 0 (outer w))]) = _
    rw [show field 1 (outer w) = unary r from hT 1,show field 0 (outer w) = ctx from hT 0,
      show horizon ctx = unary capValue from hh depth v jobs roster perm orders]
    exact hs ![r,capValue]
  have hN : no w = [false] := by simp [no,StringTransducers.rewriteBits]
  change lookup (tup [index w,tup [no w,reply w]]) = _
  rw [hI,hN]
  change lookup (tup [unary (if r < capValue then 1 else 0),tup [[false],reply w]]) =
    if r < capValue then reply w else [false]
  split <;> exact hl _ _ (by simp)

/-- Repack a literal completed verifier round for the native global reply
machine without changing either the clipped raw reply or private state. -/
theorem nativeCCZClockReplyOnRecord_polytime {reply : Str → Str} (hReply : PolyTimeComputable reply) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (depth : ℕ) (jobs : List PreparationTreeKind) (roster : List Str) (π : Equiv.Perm (Positions v))
      (orders : List Bool) (r : ℕ) (raw : Str) (s : NativeCCZVerifierState),
      let order := tup (orders.map fun b => [b])
      let ctx := cczClockReplayContext depth v jobs roster (wireList (List.ofFn (flatTrapPermutation π))) order
      f (tup [verifierReplayRecord ctx r raw,s.code]) =
        reply (tup [cczGlobalClockRequest depth (3*7^v) r jobs s roster,cczStaticReplyContext π raw,order]) := by
  obtain ⟨setup,hSetup,hA⟩ := nativeCCZClockSetup_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pos hPos hP using (fun j : Fin 8 => tupField_polytime j)
  let record (j : Fin 3) := field j ∘ pair 0
  have hRecord (j : Fin 3) : PolyTimeComputable (record j) := (hField j).comp (hPair 0)
  let context (j : Fin 8) := pos j ∘ record 0
  have hContext (j : Fin 8) : PolyTimeComputable (context j) := (hPos j).comp (hRecord 0)
  let clock (w : Str) := setup (tup [record 0 w,record 1 w,pair 1 w])
  have hClock : PolyTimeComputable clock := by
    apply hSetup.comp
    apply tuple_polytime [record 0,record 1,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hRecord 0
    · exact hRecord 1
    · exact hPair 1
  let staticCtx (w : Str) := tup [context 2 w,context 5 w,context 6 w,record 2 w]
  have hStatic : PolyTimeComputable staticCtx := by
    apply tuple_polytime [context 2,context 5,context 6,record 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact hContext _ | exact hRecord _
  refine ⟨fun w => reply (tup [clock w,staticCtx w,context 7 w]),hReply.comp (tuple_polytime [clock,staticCtx,context 7] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hClock
    · exact hStatic
    · exact hContext 7
  intro v depth jobs roster π orders r raw s order ctx
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let row := verifierReplayRecord ctx r raw
  let w := tup [row,s.code]
  let a : Fin 3 → Str := ![ctx,unary r,raw]
  let b : Fin 8 → Str := ![unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,order]
  have hR (j : Fin 3) : record j w = a j := (congrArg (field j) (hp 0 ![row,s.code])).trans (hF j a)
  have hC (j : Fin 8) : context j w = b j := (congrArg (pos j) (hR 0)).trans (hP j b)
  have hClock' : clock w = cczGlobalClockRequest depth (3*7^v) r jobs s roster := by
    change setup (tup [record 0 w,record 1 w,pair 1 w]) = _
    rw [hR,hR,show pair 1 w = s.code from hp 1 ![row,s.code]]
    exact hA depth v jobs roster perm order r s
  have hStatic' : staticCtx w = cczStaticReplyContext π raw := by
    change tup [context 2 w,context 5 w,context 6 w,record 2 w] = _
    rw [hC,hC,hC,hR]
    rfl
  change reply (tup [clock w,staticCtx w,context 7 w]) = _
  rw [hClock',hStatic',show context 7 w = order from hC 7]

end QSampVerif.TriorthogonalCCZ
