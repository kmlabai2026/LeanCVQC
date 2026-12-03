import Theorems.Lem_QSampVerif_ProtocolFourDistillationDispatch
import Theorems.Lem_QSampVerif_ProtocolDistillationTreePrograms

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif

open QAlgorithms.Complexity Distillation HonestSourceEval UnaryTupleArithmetic

/-- On a scheduled round, select the original preparation job, build the
public commands for its disclosed wires, and send the command of its
current internal node. Only the command reaches the prover. -/
theorem fourDistillationCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (jobs : List PreparationTreeKind) (roster : List Str) (depth v base ambient sourceRounds gates reports round : ℕ)
      (plans : List MBQCCopyPlan) (keys : List Str) (job : Fin jobs.length)
      (L : PreparationLeafPlacement jobs[job] v base ambient sourceRounds plans)
      (nodeIndex : Fin (fourTreeNodeOrder depth).length) (hLeaves : L.selected.length = 4^depth),
      round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
      fourDistillationRoundAddress jobs depth round = (job.val,nodeIndex.val) →
      roster.length = jobs.length →
      roster[job.val]? = some (tup (preparationSelectedRunBank jobs[job] v base L.first
        (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected)) →
      6*jobs[job].resourceRows v ≤ gates → 3*jobs[job].resourceRows v ≤ reports →
      f (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
        unary gates,unary reports,tup roster]) =
        ((fourTreeNodeOrder depth)[nodeIndex]).program (jobs[job].distillationOrientation v)
          (L.fourPlacement hLeaves) gates reports := by
  obtain ⟨select,hSelect,hs⟩ := fourDistillationRoundAddress_polytime
  obtain ⟨compile,hCompile,hc⟩ := PreparationLeafPlacement.distillationTreePrograms_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let address := select ∘ args
  let job := pair 0 ∘ address
  let node := pair 1 ∘ address
  have hJob : PolyTimeComputable job := (hPair 0).comp (hSelect.comp hArgs)
  have hNode : PolyTimeComputable node := (hPair 1).comp (hSelect.comp hArgs)
  let kind (w : Str) := lookup (tup [job w,field 0 w])
  have hKind : PolyTimeComputable kind := hLookup.comp (hJob.tup2 (hField 0))
  let bank (w : Str) := lookup (tup [job w,field 7 w])
  have hBank : PolyTimeComputable bank := hLookup.comp (hJob.tup2 (hField 7))
  let prep (w : Str) := tup [field 4 w,tup [field 3 w,kind w],bank w]
  have hPrep : PolyTimeComputable prep := by
    apply tuple_polytime [field 4,fun w => tup [field 3 w,kind w],bank]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 4
    · exact (hField 3).tup2 hKind
    · exact hBank
  let programs (w : Str) := compile (tup [field 5 w,field 6 w,prep w])
  have hPrograms : PolyTimeComputable programs := by
    apply hCompile.comp
    apply tuple_polytime [field 5,field 6,prep]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 5
    · exact hField 6
    · exact hPrep
  refine ⟨fun w => lookup (tup [node w,programs w]),hLookup.comp (hNode.tup2 hPrograms),?_⟩
  intro jobs roster depth v base ambient sourceRounds gates reports round plans keys j L i hLeaves
    hRange hAddress hSize hAt hGates hReports
  let a : Fin 8 → Str := ![preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
    unary gates,unary reports,tup roster]
  let w := tup (List.ofFn a)
  let k := jobs[j]
  let resource := tup (preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected)
  let choices := (fourTreeNodeOrder depth).map fun node =>
    node.program (k.distillationOrientation v) (L.fourPlacement hLeaves) gates reports
  have hA (b : Fin 8) : field b w = a b := hF b a
  have hPos : address w = tup [unary j.val,unary i.val] := by
    change select (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [hA 0,hA 1,hA 2]
    have h := hs jobs depth round hRange
    change select (tup [preparationJobsCode jobs,unary (4^depth),unary round]) =
      tup [unary (fourDistillationRoundAddress jobs depth round).1,unary (fourDistillationRoundAddress jobs depth round).2] at h
    rw [hAddress] at h
    exact h
  have hJob' : job w = unary j.val :=
    (congrArg (pair 0) hPos).trans (hP 0 ![unary j.val,unary i.val])
  have hNode' : node w = unary i.val :=
    (congrArg (pair 1) hPos).trans (hP 1 ![unary j.val,unary i.val])
  have hKind' : kind w = k.code := by
    change lookup (tup [job w,field 0 w]) = _
    rw [hJob',hA 0]
    change lookup (tup [unary j.val,tup (jobs.map PreparationTreeKind.code)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]
    rfl
  have hBank' : bank w = resource := by
    have hIn : j.val < roster.length := hSize.symm ▸ j.isLt
    have hVal : roster[j.val] = resource := Option.some.inj ((List.getElem?_eq_getElem hIn).symm.trans hAt)
    change lookup (tup [job w,field 7 w]) = _
    rw [hJob',show field 7 w = tup roster from hA 7,hl roster j.val hIn,hVal]
  have hPrep' : prep w = tup [unary ambient,tup [unary (7^v),k.code],resource] := by
    change tup [field 4 w,tup [field 3 w,kind w],bank w] = _
    rw [show field 4 w = unary ambient from hA 4,show field 3 w = unary (7^v) from hA 3,hKind',hBank']
  have hPrograms' : programs w = tup choices := by
    change compile (tup [field 5 w,field 6 w,prep w]) = _
    rw [show field 5 w = unary gates from hA 5,show field 6 w = unary reports from hA 6,hPrep']
    exact hc L keys hLeaves gates reports hGates hReports
  change lookup (tup [node w,programs w]) = _
  rw [hNode',hPrograms',hl _ _ (by simpa only [choices,List.length_map] using i.isLt)]
  simp only [choices,List.getElem_map]
  rfl

end QSampVerif
