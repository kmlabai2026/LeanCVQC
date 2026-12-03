import Theorems.Lem_QSampVerif_ProtocolFourDistillationDispatch
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalProgram

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The decoration stage preserves the original global roster order. -/
def gadgetTerminalJobIndices (jobs : List PreparationTreeKind) : List ℕ :=
  (List.range jobs.length).filter (fun j => decide (jobs.getD j .ccz = .cnotPair))

theorem gadgetTerminalJobIndices_valid (jobs : List PreparationTreeKind) (j : ℕ)
    (h : j ∈ gadgetTerminalJobIndices jobs) : j < jobs.length ∧ jobs.getD j .ccz = .cnotPair := by
  obtain ⟨hAt,hKind⟩ := List.mem_filter.mp h
  exact ⟨List.mem_range.mp hAt,of_decide_eq_true hKind⟩

theorem gadgetTerminalJobIndices_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs : List PreparationTreeKind, f (preparationJobsCode jobs) =
      tup ((gadgetTerminalJobIndices jobs).map unary) :=
  preparationJobIndices_polytime (fun k => decide (k = .cnotPair))

/-- Exactly one terminal gate layer follows for each distilled CNOT pair. -/
def protocolGadgetTerminalRounds (lam : ℕ) (C : TargetCircuit) : ℕ :=
  (gadgetTerminalJobIndices (protocolPreparationJobs lam C)).length

def protocolFourAndGadgetRounds (lam : ℕ) (C : TargetCircuit) : ℕ :=
  protocolFourDistillationRounds lam C+protocolGadgetTerminalRounds lam C

theorem protocolGadgetTerminalRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolGadgetTerminalRounds lam C) := by
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨select,hSelect,hs⟩ := gadgetTerminalJobIndices_polytime
  obtain ⟨count,hCount,hc⟩ := NativeProgramEncoding.count_rows_polytime
  refine ⟨count ∘ select ∘ jobs,hCount.comp (hSelect.comp hJobs),?_⟩
  intro lam C
  change count (select (jobs (commonInput lam C))) = _
  rw [hj,hs,hc,List.length_map]
  rfl

theorem protocolFourAndGadgetRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolFourAndGadgetRounds lam C) := by
  obtain ⟨four,hFour,hf⟩ := protocolFourDistillationRounds_polytime
  obtain ⟨terminal,hTerminal,ht⟩ := protocolGadgetTerminalRounds_polytime
  refine ⟨fun w => four w ++ terminal w,hFour.append hTerminal,?_⟩
  intro lam C
  change four (commonInput lam C) ++ terminal (commonInput lam C) = _
  rw [hf,ht]
  exact (List.replicate_add _ _ true).symm

/-- The selected global ordinal has its original accepted preparation record
and is used directly for both the public command and the verifier's keys. -/
theorem gadgetTerminalRosterRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (jobs : List PreparationTreeKind) (roster : List Str)
      (i : Fin (gadgetTerminalJobIndices jobs).length),
      let job := (gadgetTerminalJobIndices jobs)[i]
      ∀ h : job < roster.length,
        f (tup [preparationJobsCode jobs,unary i.val,tup roster]) = roster[job]'h := by
  obtain ⟨indices,hIndices,hi⟩ := gadgetTerminalJobIndices_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let request (w : Str) := lookup (tup [field 1 w,indices (field 0 w)])
  have hRequest : PolyTimeComputable request := hLookup.comp ((hField 1).tup2 (hIndices.comp (hField 0)))
  refine ⟨fun w => lookup (tup [request w,field 2 w]),hLookup.comp (hRequest.tup2 (hField 2)),?_⟩
  intro jobs roster i job h
  let a : Fin 3 → Str := ![preparationJobsCode jobs,unary i.val,tup roster]
  let w := tup (List.ofFn a)
  have hRequest' : request w = unary job := by
    change lookup (tup [field 1 w,indices (field 0 w)]) = _
    rw [show field 1 w = unary i.val from hF 1 a,show field 0 w = preparationJobsCode jobs from hF 0 a,hi]
    rw [hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
    rfl
  change lookup (tup [request w,field 2 w]) = _
  rw [hRequest',show field 2 w = tup roster from hF 2 a,hl _ _ h]

end QSampVerif
