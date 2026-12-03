import Theorems.Lem_QSampVerif_VerifierClippedReply
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_NativeDistillationReportAssembly
import Theorems.Lem_QSampVerif_HonestSourceEvalBounds

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation

/-- The replay record carries the original verifier context, chronological
index and clipped response to the corresponding actual command. -/
def verifierReplayRecord (context : Str) (i : ℕ) (reply : Str) : Str := tup [context,unary i,reply]

def verifierReplayTranscript (start horizon : ℕ) (seed context : Str) (cap : ℕ) (tr : List (Str × Str)) : List Str :=
  seed :: (List.range (min (tr.length-start) horizon)).map (fun i =>
    verifierReplayRecord context i ((((tr[start+i]?).map Prod.snd).getD []).take cap))

/-- Read the completed suffix's original clipped replies in order. The
initial record is constructed from the same original verifier view. -/
theorem verifierReplayTranscript_polytime {start horizon : Str → ℕ} {seed context : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x)))
    (hHorizon : PolyTimeComputable (fun x => unary (horizon x)))
    (hSeed : PolyTimeComputable seed) (hContext : PolyTimeComputable context) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) x tape (tr : List (Str × Str)),
        let view := V.view x tape tr
        f view = tup (verifierReplayTranscript (start x) (horizon x) (seed view) (context view) (V.msgBound x) tr) := by
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨raw,hRaw,hr⟩ := verifierClippedReply_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨minimum,hMinimum,hm⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (argument 0) (argument 1)
  obtain ⟨common,hCommon,hCommonAt⟩ := tupField_polytime (0 : Fin 3)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let first (w : Str) := unary (start (common w))
  let total (w : Str) := unary (horizon (common w))
  have hFirst : PolyTimeComputable first := hStart.comp hCommon
  have hTotal : PolyTimeComputable total := hHorizon.comp hCommon
  let offset (w : Str) := first (pair 0 w) ++ pair 1 w
  have hOffset : PolyTimeComputable offset := (hFirst.comp (hPair 0)).append (hPair 1)
  let reply (w : Str) := raw (tup [pair 0 w,offset w])
  have hReply : PolyTimeComputable reply := hRaw.comp ((hPair 0).tup2 hOffset)
  let fs := [context ∘ pair 0,pair 1,reply]
  let emit (w : Str) := selfDelim (tup (fs.map fun f => f w))
  have hEmit : PolyTimeComputable emit := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hContext.comp (hPair 0)
    · exact hPair 1
    · exact hReply
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let relative (w : Str) := subtract (tup [count w,first w])
  have hRelative : PolyTimeComputable relative := hSubtract.comp (hCount.tup2 hFirst)
  let number (w : Str) := minimum (tup [relative w,total w])
  have hNumber : PolyTimeComputable number := hMinimum.comp (hRelative.tup2 hTotal)
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => selfDelim (seed w) ++ loop (tup [identity w,number w]),
    (StringTransducers.selfDelim_polytime.comp hSeed).append (hLoop.comp (hIdentity.tup2 hNumber)),?_⟩
  intro V x tape tr view
  let base := start x
  let completed := min (tr.length-base) (horizon x)
  let clipped := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have hx : common view = x := hCommonAt ![x,tape,clipped]
  have hFirst' : first view = unary base := congrArg (fun x => unary (start x)) hx
  have hTotal' : total view = unary (horizon x) := congrArg (fun x => unary (horizon x)) hx
  have hRelative' : relative view = unary (tr.length-base) := by
    change subtract (tup [count view,first view]) = _
    rw [show count view = unary tr.length from hc V x tape tr,hFirst']
    exact hs ![tr.length,base]
  have hNumber' : number view = unary completed := by
    change minimum (tup [relative view,total view]) = _
    rw [hRelative',hTotal']
    have ht := hm ![tr.length-base,horizon x]
    change minimum (tup [unary (tr.length-base),unary (horizon x)]) =
      unary (if tr.length-base < horizon x then tr.length-base else horizon x) at ht
    rw [ht]
    by_cases h : tr.length-base < horizon x
    · rw [if_pos h,show completed = tr.length-base from Nat.min_eq_left h.le]
    · rw [if_neg h,show completed = horizon x from Nat.min_eq_right (Nat.le_of_not_gt h)]
  have hEmit' (i : ℕ) (hi : i ∈ List.range completed) :
      emit (tup [view,unary i]) = selfDelim (verifierReplayRecord (context view) i
        ((((tr[base+i]?).map Prod.snd).getD []).take (V.msgBound x))) := by
    have hIndex : base+i < tr.length := by
      have h1 := (List.mem_range.mp hi).trans_le (Nat.min_le_left (tr.length-base) (horizon x))
      omega
    let w := tup [view,unary i]
    have h0 : pair 0 w = view := hP 0 ![view,unary i]
    have h1 : pair 1 w = unary i := hP 1 ![view,unary i]
    have hOffset' : offset w = unary (base+i) := by
      change first (pair 0 w) ++ pair 1 w = _
      rw [h0,h1,hFirst']
      exact (List.replicate_add base i true).symm
    have hRaw' : reply w = (tr[base+i]'hIndex).2.take (V.msgBound x) := by
      change raw (tup [pair 0 w,offset w]) = _
      rw [h0,hOffset']
      exact hr V x tape tr ⟨base+i,hIndex⟩
    change selfDelim (tup [context (pair 0 w),pair 1 w,reply w]) = _
    rw [h0,h1,hRaw',List.getElem?_eq_getElem hIndex]
    rfl
  have hId : identity view = view := by simp [identity,StringTransducers.rewriteBits]
  change selfDelim (seed view) ++ loop (tup [identity view,number view]) = _
  rw [hId,hNumber',hl,List.flatMap_congr hEmit']
  simp only [verifierReplayTranscript,tup,List.flatMap_cons,List.flatMap_map]
  rfl

/-- The bounded interpreter keeps a string state at most as long as its
current record. Semantic callers include enough storage in each record
for the exact keys and output addresses of a successful update. -/
def boundedVerifierStep (step : Str → Str) (record state : Str) : Str :=
  (step (tup [record,state])).take record.length

theorem boundedVerifierReplay_polytime {step : Str → Str} (hStep : PolyTimeComputable step) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ records : List Str,
        f (tup records) = records.foldl (fun state record => boundedVerifierStep step record state) [] := by
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨minimum,hMinimum,hm⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (argument 0) (argument 1)
  obtain ⟨record,hRecord,hr⟩ := tupField_polytime (0 : Fin 2)
  let room (w : Str) := unary (record w).length
  let used (w : Str) := unary (step w).length
  have hRoom : PolyTimeComputable room := unaryLength_polytime.comp hRecord
  have hUsed : PolyTimeComputable used := unaryLength_polytime.comp hStep
  let limit (w : Str) := minimum (tup [room w,used w])
  have hLimit : PolyTimeComputable limit := hMinimum.comp (hRoom.tup2 hUsed)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let boundStep (w : Str) := slice (tup [step w,zero w,limit w])
  have hBoundStep : PolyTimeComputable boundStep := by
    apply hSlice.comp
    apply tuple_polytime [step,zero,limit]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hStep
    · exact hZero
    · exact hLimit
  have hStepSpec (r s : Str) : boundStep (tup [r,s]) = boundedVerifierStep step r s := by
    let w := tup [r,s]
    have hRoom' : room w = unary r.length := congrArg (fun t : Str => unary t.length) (hr ![r,s])
    have hLimit' : limit w = unary (min r.length (step w).length) := by
      change minimum (tup [room w,unary (step w).length]) = _
      rw [hRoom']
      have ht := hm ![r.length,(step w).length]
      change minimum (tup [unary r.length,unary (step w).length]) = _ at ht
      rw [ht]
      by_cases h : r.length < (step w).length
      · simp [h,Nat.min_eq_left h.le]
      · simp [h,Nat.min_eq_right (Nat.le_of_not_gt h)]
    have hZero' : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    change slice (tup [step w,zero w,limit w]) = (step w).take r.length
    rw [hZero',hLimit',hs _ _ _ (by simpa only [Nat.zero_add] using Nat.min_le_right r.length (step w).length),List.drop_zero]
    by_cases h : r.length ≤ (step w).length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h),List.take_length,List.take_of_length_le (Nat.le_of_not_ge h)]
  have hFieldLength (fields : List Str) (r : Str) (h : r ∈ fields) : r.length ≤ (tup fields).length := by
    induction fields with
    | nil => contradiction
    | cons x xs ih =>
      change r.length ≤ (selfDelim x ++ tup xs).length
      rw [List.length_append,selfDelim_length]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega
  have hFoldLength (fields : List Str) (cap : ℕ) (hcap : ∀ r ∈ fields, r.length ≤ cap)
      (state : Str) (hState : state.length ≤ cap) :
      (fields.foldl (fun s r => boundStep (tup [r,s])) state).length ≤ cap := by
    induction fields generalizing state with
    | nil => exact hState
    | cons r rs ih =>
      rw [List.foldl_cons]
      apply ih (fun q hq => hcap q (List.mem_cons_of_mem _ hq))
      rw [hStepSpec,boundedVerifierStep,List.length_take]
      exact (Nat.min_le_left _ _).trans (hcap r List.mem_cons_self)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.boundedFoldl_polytime hBoundStep
    (id : List Str → List Str) Polynomial.X (fun records i _ => by
      rw [Polynomial.eval_X]
      exact hFoldLength (records.take i) (tup records).length
        (fun r mr => hFieldLength records r (List.mem_of_mem_take mr)) [] (Nat.zero_le _))
  refine ⟨f,hf,fun records => (h records).trans ?_⟩
  have hFunctions : (fun s r => boundStep (tup [r,s])) = fun s r => boundedVerifierStep step r s :=
    funext fun s => funext fun r => hStepSpec r s
  rw [hFunctions]
  rfl

end QSampVerif
