import Theorems.Lem_QSampVerif_ProtocolSelectedRunBank

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The two public fields of one terminal reveal: its mask and increasing
list of selected copy indices. -/
abbrev PreparationRevealRow := Str × List ℕ

def preparationRevealRowCode (row : PreparationRevealRow) : Str := tup [row.1,tup (row.2.map unary)]

def preparationRevealCopyOffset (rows : List PreparationRevealRow) (i : ℕ) : ℕ :=
  ((rows.take i).map fun row => row.1.length).sum

private theorem preparationRevealMaskSize_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ rows : List PreparationRevealRow, f (tup (rows.map preparationRevealRowCode)) =
      unary ((rows.map fun row => row.1.length).sum) := by
  obtain ⟨mask,hMask,hm⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (unaryLength_polytime.comp hMask)
  refine ⟨f,hf,?_⟩
  intro rows
  have hMaskAt (p : PreparationRevealRow) : mask (preparationRevealRowCode p) = p.1 := hm ![p.1,tup (p.2.map unary)]
  rw [h,List.flatMap_map]
  simp only [Function.comp_apply,hMaskAt]
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,ih]
    exact (List.replicate_add p.1.length (ps.map fun row => row.1.length).sum true).symm

/-- Organize the authenticated leaves per preparation job, preserving
both the announced leaf order and the original job order. -/
def preparationSelectedRosterBank (v base : ℕ) (jobs : List PreparationTreeKind) (reveals : List PreparationRevealRow)
    (copies : List MBQCVerifierCopy) (keys : List Str) : List Str :=
  (List.range jobs.length).map fun i =>
    tup (preparationSelectedRunBank (jobs.getD i .zero) v base (preparationRevealCopyOffset reveals i) copies keys
      (reveals.getD i ([],[])).2)

/-- The full resource handoff is computed by a single polynomial-time pass
that uses prior copy counts to translate every local reveal index. -/
theorem preparationSelectedRosterBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v base n (jobs : List PreparationTreeKind) (reveals : List PreparationRevealRow)
      (copies : List MBQCVerifierCopy) (keys : List Str),
      jobs.length = reveals.length →
      (∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
        let pos := preparationRevealCopyOffset reveals i.val + j
        ∃ h : pos < copies.length,
          let p := copies[pos]'h
          (p.layout.rows,p.layout.columns) = jobs[i].dimensions v ∧
          base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n ∧
          mbqcTerminalKeyIndex copies pos 0+p.layout.rows ≤ keys.length) →
      f (tup [unary (7^v),unary base,tup [tup (copies.map MBQCVerifierCopy.code),tup keys],
        preparationJobsCode jobs,tup (reveals.map preparationRevealRowCode),unary jobs.length]) =
        tup (preparationSelectedRosterBank v base jobs reveals copies keys) := by
  obtain ⟨render,hRender,hr⟩ := preparationSelectedRunBank_polytime
  obtain ⟨width,hWidth,hw⟩ := preparationRevealMaskSize_polytime
  obtain ⟨prefixRows,hPrefix,hp⟩ := tuplePrefix_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 6 => tupField_polytime i)
  let arg (i : Fin 6) := field i ∘ outer 0
  have hArg (i : Fin 6) : PolyTimeComputable (arg i) := (hField i).comp (hOuter 0)
  let atIndex (i : Fin 6) (w : Str) := lookup (tup [outer 1 w,arg i w])
  have hAtIndex (i : Fin 6) : PolyTimeComputable (atIndex i) := hLookup.comp ((hOuter 1).tup2 (hArg i))
  let selected := outer 1 ∘ atIndex 4
  have hSelected : PolyTimeComputable selected := (hOuter 1).comp (hAtIndex 4)
  let start (w : Str) := width (prefixRows (tup [arg 4 w,outer 1 w]))
  have hStart : PolyTimeComputable start := hWidth.comp (hPrefix.comp ((hArg 4).tup2 (hOuter 1)))
  let resource (w : Str) := tup [arg 0 w,atIndex 3 w]
  have hResource : PolyTimeComputable resource := (hArg 0).tup2 (hAtIndex 3)
  let header (w : Str) := tup [resource w,arg 1 w,arg 2 w,start w]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [resource,arg 1,arg 2,start]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hResource
    · exact hArg 1
    · exact hArg 2
    · exact hStart
  let row (w : Str) := selfDelim (render (selfDelim (header w) ++ selected w))
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (hRender.comp ((StringTransducers.selfDelim_polytime.comp hHeader).append hSelected))
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,field 5 w]),hLoop.comp (hIdent.tup2 (hField 5)),?_⟩
  intro v base n jobs reveals copies keys hLen hValid
  let bank := tup [tup (copies.map MBQCVerifierCopy.code),tup keys]
  let a : Fin 6 → Str := ![unary (7^v),unary base,bank,preparationJobsCode jobs,
    tup (reveals.map preparationRevealRowCode),unary jobs.length]
  let input := tup (List.ofFn a)
  have hRowAt (i : ℕ) (hi : i < jobs.length) :
      row (tup [input,unary i]) = selfDelim (tup (preparationSelectedRunBank (jobs.getD i .zero) v base
        (preparationRevealCopyOffset reveals i) copies keys (reveals.getD i ([],[])).2)) := by
    let w := tup [input,unary i]
    let ix : Fin jobs.length := ⟨i,hi⟩
    have hRi : i < reveals.length := hLen ▸ hi
    let r := reveals[i]
    have h0 : outer 0 w = input := hO 0 ![input,unary i]
    have h1 : outer 1 w = unary i := hO 1 ![input,unary i]
    have hA (j : Fin 6) : arg j w = a j := by
      change field j (outer 0 w) = _
      rw [h0]
      exact hF j a
    have hRecord : atIndex 4 w = preparationRevealRowCode r := by
      change lookup (tup [outer 1 w,arg 4 w]) = _
      rw [h1,show arg 4 w = tup (reveals.map preparationRevealRowCode) from hA 4,
        hl _ _ (by simpa only [List.length_map] using hRi),List.getElem_map]
    have hSelectedEq : selected w = tup (r.2.map unary) := by
      change outer 1 (atIndex 4 w) = _
      rw [hRecord]
      exact hO 1 ![r.1,tup (r.2.map unary)]
    have hKind : atIndex 3 w = jobs[i].code := by
      change lookup (tup [outer 1 w,arg 3 w]) = _
      rw [h1,show arg 3 w = tup (jobs.map PreparationTreeKind.code) from hA 3,
        hl _ _ (by simpa only [List.length_map] using hi),List.getElem_map]
    have hStartEq : start w = unary (preparationRevealCopyOffset reveals i) := by
      change width (prefixRows (tup [arg 4 w,outer 1 w])) = _
      rw [show arg 4 w = tup (reveals.map preparationRevealRowCode) from hA 4,h1,
        hp _ _ (by simpa only [List.length_map] using hRi.le),← List.map_take,hw]
      rfl
    have hHeaderEq : header w = tup [tup [unary (7^v),jobs[i].code],unary base,bank,unary (preparationRevealCopyOffset reveals i)] := by
      change tup [tup [arg 0 w,atIndex 3 w],arg 1 w,arg 2 w,start w] = _
      rw [show arg 0 w = unary (7^v) from hA 0,hKind,show arg 1 w = unary base from hA 1,show arg 2 w = bank from hA 2,hStartEq]
    have hValid' (j : ℕ) (hj : j ∈ r.2) := hValid ix j (by rwa [List.getD_eq_getElem _ _ hRi])
    change selfDelim (render (selfDelim (header w) ++ selected w)) = _
    rw [hHeaderEq,hSelectedEq,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hRi]
    exact congrArg selfDelim (hr jobs[i] v base n (preparationRevealCopyOffset reveals i) copies keys r.2 hValid')
  change loop (tup [ident input,field 5 input]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],show field 5 input = unary jobs.length from hF 5 a,h]
  change ((List.range jobs.length).flatMap fun i => row (tup [input,unary i])) = _
  rw [List.flatMap_congr (fun i hi => hRowAt i (List.mem_range.mp hi))]
  simp only [tup,preparationSelectedRosterBank,List.flatMap_map]

end QSampVerif
