import Theorems.Lem_QSampVerif_ProtocolFourDistillationVerdict
import Theorems.Lem_QSampVerif_ProtocolFourDistillationContext
import Theorems.Lem_QSampVerif_VerifierClippedReply

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation HonestSourceEval UnaryTupleArithmetic

def FourRosterReplySpec (verdict f : Str → Str) : Prop :=
  ∀ (jobs : List PreparationTreeKind) depth v round (roster : List Str) (perm : Str) (secrets : List Bool)
    (raw : Str) (j : Fin jobs.length),
    round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
    (fourDistillationRoundAddress jobs depth round).1 = j.val →
    let context := tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,
      perm,tup (secrets.map fun b => [b])]
    let width := 3*jobs[j].resourceRows v
    f (tup [context,unary round,raw]) =
      if width ≤ raw.length then
        verdict (tup [preparationJobsCode jobs,unary (4^depth),unary round,
          tup [unary (7^v),perm,raw.take width],tup [tup roster,tup (secrets.map fun b => [b])]])
      else [false]

/-- Evaluate the checked physical record at one scheduled node. The
report prefix has the actual width of that node's measurement, even if
the shared honest interpreter uses more report slots. -/
theorem fourDistillationReply_polytime {verdict : Str → Str} (hVerdict : PolyTimeComputable verdict) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      FourRosterReplySpec verdict f := by
  obtain ⟨select,hSelect,hs⟩ := fourDistillationRoundAddress_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨resource,hResource,hr⟩ := preparationResourceRows_polytime
  obtain ⟨triple,hTriple,ht⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨slice,hSlice,hc⟩ := rawBitSlice_polytime
  obtain ⟨enough,hEnough,he⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  choose ctx hCtx hC using (fun i : Fin 6 => tupField_polytime i)
  obtain ⟨first,hFirst,hf⟩ := tupField_polytime (0 : Fin 2)
  let col (i : Fin 6) := ctx i ∘ field 0
  have hCol (i : Fin 6) : PolyTimeComputable (col i) := (hCtx i).comp (hField 0)
  let selectInput (w : Str) := tup [col 0 w,col 1 w,field 1 w]
  have hSI : PolyTimeComputable selectInput := by
    apply tuple_polytime [col 0,col 1,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCol 0
    · exact hCol 1
    · exact hField 1
  let job := first ∘ select ∘ selectInput
  have hJob : PolyTimeComputable job := hFirst.comp (hSelect.comp hSI)
  let kind (w : Str) := lookup (tup [job w,col 0 w])
  have hKind : PolyTimeComputable kind := hLookup.comp (hJob.tup2 (hCol 0))
  let size (w : Str) := triple (selfDelim (resource (tup [col 2 w,kind w])))
  have hSize : PolyTimeComputable size := hTriple.comp (StringTransducers.selfDelim_polytime.comp
    (hResource.comp ((hCol 2).tup2 hKind)))
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let trim (w : Str) := slice (tup [field 2 w,zero w,size w])
  have hTrim : PolyTimeComputable trim := by
    apply hSlice.comp
    apply tuple_polytime [field 2,zero,size]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 2
    · exact hZero
    · exact hSize
  let header (w : Str) := tup [col 2 w,col 4 w,trim w]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [col 2,col 4,trim]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCol 2
    · exact hCol 4
    · exact hTrim
  let data (w : Str) := tup [col 3 w,col 5 w]
  have hData : PolyTimeComputable data := (hCol 3).tup2 (hCol 5)
  let args (w : Str) := tup [col 0 w,col 1 w,field 1 w,header w,data w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [col 0,col 1,field 1,header,data]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hCol 0
    · exact hCol 1
    · exact hField 1
    · exact hHeader
    · exact hData
  let allow (w : Str) := enough (tup [unary (field 2 w).length,size w])
  have hAllow : PolyTimeComputable allow := hEnough.comp ((unaryLength_polytime.comp (hField 2)).tup2 hSize)
  refine ⟨fun w => lookup (tup [allow w,tup [reject w,verdict (args w)]]),
    hLookup.comp (hAllow.tup2 (hReject.tup2 (hVerdict.comp hArgs))),?_⟩
  intro jobs depth v round roster perm secrets raw j hRange hAddr context width
  let c : Fin 6 → Str := ![preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,
    perm,tup (secrets.map fun b => [b])]
  let a : Fin 3 → Str := ![context,unary round,raw]
  let w := tup (List.ofFn a)
  let k := jobs[j]
  have h0 : field 0 w = context := hF 0 a
  have h1 : field 1 w = unary round := hF 1 a
  have h2 : field 2 w = raw := hF 2 a
  have hAt (i : Fin 6) : col i w = c i := (congrArg (ctx i) h0).trans (hC i c)
  have hJob' : job w = unary j.val := by
    change first (select (tup [col 0 w,col 1 w,field 1 w])) = _
    rw [show col 0 w = preparationJobsCode jobs from hAt 0,show col 1 w = unary (4^depth) from hAt 1,h1]
    have h := hs jobs depth round hRange
    rw [h]
    let a := fourDistillationRoundAddress jobs depth round
    exact (hf ![unary a.1,unary a.2]).trans (congrArg unary hAddr)
  have hKind' : kind w = k.code := by
    change lookup (tup [job w,col 0 w]) = _
    rw [hJob',hAt 0]
    change lookup (tup [unary j.val,tup (jobs.map PreparationTreeKind.code)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]
    rfl
  have hSize' : size w = unary width := by
    change triple (selfDelim (resource (tup [col 2 w,kind w]))) = _
    rw [show col 2 w = unary (7^v) from hAt 2,hKind',hr]
    have hIn : input (![k.resourceRows v] : Fin 1 → ℕ) = selfDelim (unary (k.resourceRows v)) := by simp [input,tup]
    rw [← hIn]
    exact ht ![k.resourceRows v]
  have he1 : allow w = unary (if raw.length < width then 0 else 1) := by
    change enough (tup [unary (field 2 w).length,size w]) = _
    rw [h2,hSize']
    exact he ![raw.length,width]
  have hByte : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have hReject' : reject w = [false] := by
    simp only [reject,StringTransducers.rewriteBits,hByte,List.append_nil]
  change lookup (tup [allow w,tup [reject w,verdict (args w)]]) = _
  rw [he1,hReject']
  by_cases hEnough : width ≤ raw.length
  · rw [if_pos hEnough,if_neg (Nat.not_lt_of_ge hEnough),hl _ _ (by simp)]
    have hTrim' : trim w = raw.take width := by
      change slice (tup [field 2 w,zero w,size w]) = _
      have hz : zero w = unary 0 := by
        simp only [zero,StringTransducers.rewriteBits,hByte,List.append_nil,unary,List.replicate_zero]
      rw [h2,hz,hSize',hc _ _ _ (by omega),List.drop_zero]
    change verdict (tup [col 0 w,col 1 w,field 1 w,tup [col 2 w,col 4 w,trim w],tup [col 3 w,col 5 w]]) = _
    rw [hAt 0,hAt 1,h1,hAt 2,hAt 4,hTrim',hAt 3,hAt 5]
    rfl
  · rw [if_neg hEnough,if_pos (Nat.lt_of_not_ge hEnough),hl _ _ (by simp)]
    rfl

end QSampVerif
