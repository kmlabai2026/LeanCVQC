import Theorems.Lem_QSampVerif_ProtocolCCZDistillationHorizon
import Theorems.Lem_QSampVerif_ProtocolFourDistillationDispatch
import Theorems.Lem_QSampVerif_CCZNativeGlobalJobAddress

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The native CCZ roots occur in the original preparation roster order,
and each index is the first job of its own complete gate block. -/
def cczRootJobIndices (jobs : List PreparationTreeKind) : List ℕ :=
  (List.range jobs.length).filter (fun j => decide (jobs.getD j .ccz = .ccz))

theorem cczRootJobIndices_length (jobs : List PreparationTreeKind) :
    (cczRootJobIndices jobs).length = (jobs.filter fun k => decide (k = .ccz)).length := by
  have hList : (List.range jobs.length).map (fun j => jobs.getD j .ccz) = jobs := by
    apply List.ext_getElem
    · simp
    · intro j hj hJ
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hJ]
  have hMap : (cczRootJobIndices jobs).map (fun j => jobs.getD j .ccz) =
      jobs.filter (fun k => decide (k = .ccz)) := by
    conv_rhs => rw [← hList]
    simp only [cczRootJobIndices,List.filter_map,Function.comp_def]
  simpa only [List.length_map] using congrArg List.length hMap

theorem cczRootJobIndices_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs : List PreparationTreeKind, f (preparationJobsCode jobs) = tup ((cczRootJobIndices jobs).map unary) :=
  QSampVerif.preparationJobIndices_polytime (fun k => decide (k = .ccz))

private theorem cczGateJobs_first (nodes : ℕ) :
    ∃ rest, gatePreparationJobs nodes true = .ccz :: rest ∧ .ccz ∉ rest := by
  let rest := cczEvaluationJobs.tail ++ (List.replicate nodes cczDistillationNodeJobs).flatten
  refine ⟨rest,rfl,?_⟩
  have hEvaluation : PreparationTreeKind.ccz ∉ cczEvaluationJobs.tail := by decide
  have hNode : PreparationTreeKind.ccz ∉ cczDistillationNodeJobs := by decide
  have hAux : PreparationTreeKind.ccz ∉ (List.replicate nodes cczDistillationNodeJobs).flatten := by
    intro h
    obtain ⟨block,hBlock,hMember⟩ := List.mem_flatten.mp h
    exact hNode ((List.mem_replicate.mp hBlock).2 ▸ hMember)
  simpa only [rest,List.mem_append,not_or] using And.intro hEvaluation hAux

private theorem cczFlatGateJobs_block (depth : ℕ) (tags : Str) (i : ℕ)
    (hKind : (tags.flatMap (gatePreparationJobs (cczDistillationNodes depth)))[i]? = some .ccz) :
    ∃ before after, tags.flatMap (gatePreparationJobs (cczDistillationNodes depth)) =
      cczGlobalJobs depth before after ∧ before.length = i := by
  let block := gatePreparationJobs (cczDistillationNodes depth)
  induction tags generalizing i with
  | nil => simp at hKind
  | cons tag tags ih =>
    change (block tag ++ tags.flatMap block)[i]? = some .ccz at hKind
    by_cases hInside : i < (block tag).length
    · rw [List.getElem?_append_left hInside] at hKind
      cases tag with
      | false =>
        have hB : block false = [.hadamard] := rfl
        rw [hB] at hKind hInside
        have hi : i = 0 := by simpa using hInside
        simp [hi] at hKind
      | true =>
        obtain ⟨rest,hB,hRest⟩ := cczGateJobs_first (cczDistillationNodes depth)
        change block true = .ccz :: rest at hB
        rw [hB] at hKind
        have hi : i = 0 := by
          cases i with
          | zero => rfl
          | succ i =>
            rw [List.getElem?_cons_succ] at hKind
            exact (hRest (List.mem_of_getElem? hKind)).elim
        exact ⟨[],tags.flatMap block,rfl,hi.symm⟩
    · have hBefore : (block tag).length ≤ i := Nat.le_of_not_gt hInside
      rw [List.getElem?_append_right hBefore] at hKind
      obtain ⟨before,after,he,hLen⟩ := ih (i-(block tag).length) hKind
      refine ⟨block tag ++ before,after,?_,?_⟩
      · change block tag ++ tags.flatMap block = _
        rw [show tags.flatMap block = _ from he]
        simp [cczGlobalJobs,List.append_assoc]
      · rw [List.length_append,hLen]
        omega

/-- A scheduled root really has the complete CCZ preparation interval at
its absolute job address, even with other target gates on either side. -/
theorem preparationCCZRoot_hasBlock (wires depth : ℕ) (tags : Str) (index : ℕ)
    (hi : index ∈ cczRootJobIndices (preparationJobs wires (cczDistillationNodes depth) tags)) :
    ∃ before after, preparationJobs wires (cczDistillationNodes depth) tags =
      cczGlobalJobs depth before after ∧ before.length = index := by
  let jobs := preparationJobs wires (cczDistillationNodes depth) tags
  obtain ⟨hRange,hKind⟩ := List.mem_filter.mp hi
  have hIn : index < jobs.length := List.mem_range.mp hRange
  have hAt : jobs[index]? = some .ccz := by
    rw [List.getElem?_eq_getElem hIn]
    have h := of_decide_eq_true hKind
    rw [List.getD_eq_getElem _ _ hIn] at h
    exact congrArg some h
  let data := List.replicate wires PreparationTreeKind.zero
  have hJobs : jobs = data ++ tags.flatMap (gatePreparationJobs (cczDistillationNodes depth)) := rfl
  rw [hJobs] at hAt
  have hData : data.length ≤ index := by
    by_contra h
    have hL : index < data.length := Nat.lt_of_not_ge h
    rw [List.getElem?_append_left hL,List.getElem?_eq_getElem hL] at hAt
    simp [data] at hAt
  rw [List.getElem?_append_right hData] at hAt
  obtain ⟨before,after,he,hLen⟩ := cczFlatGateJobs_block depth tags (index-data.length) hAt
  refine ⟨data++before,after,?_,?_⟩
  · change jobs = _
    rw [hJobs,he]
    simp [cczGlobalJobs,List.append_assoc]
  · rw [List.length_append,hLen]
    omega

/-- Translate a chronological CCZ round into the absolute original
preparation job, the node ordinal within that tree, and its local round. -/
theorem cczRootRoundAddress_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (jobs : List PreparationTreeKind) depth k,
      let a := cczDistillationRoundAddress depth k
      ∀ h : a.1 < (cczRootJobIndices jobs).length,
        f (tup [preparationJobsCode jobs,unary (14^depth),unary k]) =
          tup [unary ((cczRootJobIndices jobs)[a.1]'h),unary a.2.1,unary a.2.2] := by
  obtain ⟨root,hRoot,hr⟩ := cczRootJobIndices_polytime
  obtain ⟨address,hAddress,ha⟩ := cczDistillationRoundAddress_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let ordinal (w : Str) := address (tup [field 1 w,field 2 w])
  have hOrdinal : PolyTimeComputable ordinal := hAddress.comp ((hField 1).tup2 (hField 2))
  let part (j : Fin 3) := field j ∘ ordinal
  have hPart (j : Fin 3) : PolyTimeComputable (part j) := (hField j).comp hOrdinal
  let job (w : Str) := lookup (tup [part 0 w,root (field 0 w)])
  have hJob : PolyTimeComputable job := hLookup.comp ((hPart 0).tup2 (hRoot.comp (hField 0)))
  refine ⟨fun w => tup [job w,part 1 w,part 2 w],tuple_polytime [job,part 1,part 2] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hJob
    · exact hPart 1
    · exact hPart 2
  intro jobs depth k a h
  let fields : Fin 3 → Str := ![preparationJobsCode jobs,unary (14^depth),unary k]
  let w := tup (List.ofFn fields)
  have hA (j : Fin 3) : field j w = fields j := hF j fields
  have hOrdinal' : ordinal w = tup [unary a.1,unary a.2.1,unary a.2.2] := by
    change address (tup [field 1 w,field 2 w]) = _
    rw [hA,hA]
    exact ha depth k
  have hPart' (j : Fin 3) : part j w = (![unary a.1,unary a.2.1,unary a.2.2] : Fin 3 → Str) j :=
    (congrArg (field j) hOrdinal').trans (hF j ![unary a.1,unary a.2.1,unary a.2.2])
  have hJob' : job w = unary ((cczRootJobIndices jobs)[a.1]'h) := by
    change lookup (tup [part 0 w,root (field 0 w)]) = _
    rw [show part 0 w = unary a.1 from hPart' 0,show field 0 w = preparationJobsCode jobs from hA 0,hr,
      hl _ _ (by simpa only [List.length_map] using h),List.getElem_map]
  change tup [job w,part 1 w,part 2 w] = _
  rw [hJob',hPart',hPart']
  rfl

end QSampVerif.TriorthogonalCCZ
