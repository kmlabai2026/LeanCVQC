import Theorems.Lem_QSampVerif_NativeSharedAdaptiveOutput
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordIndices

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open scoped Classical

noncomputable section

/-- The direct circuit and sizing proofs for the original verifier
command, before its actual padded measurement word is recorded. -/
structure SharedEvalCommand (core gates : ℕ) where
  circuit : EvalCircuit
  dataFits : circuit.N ≤ core
  gatesFit : circuit.circ.flatten.length ≤ gates

def SharedEvalRecord.toCommand {core gates reports : ℕ} (r : SharedEvalRecord core gates reports) :
    SharedEvalCommand core gates := ⟨r.circuit,r.dataFits,r.gatesFit⟩

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

private theorem placement_reportLength (R : SharedPipelinePlacement M.toTM2ComputableAux) :
    (R.step M.toTM2ComputableAux).outW.length = R.bounds.reports := by
  change (List.map _ (List.ofFn _)).length = _
  rw [List.length_map,List.length_ofFn]

private theorem literalStep_reportLength (i : Fin rounds) :
    (((fullProver M P gates reports rounds).steps[P.steps.length+i.val]?).map (fun s => s.outW.length)).getD 0 = reports := by
  rw [appendSharedPipeline_step_at M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds i]
  exact placement_reportLength M (sharedPipelineAt M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds i)

/-- Full padded replies and their original steps give certified Eval
records for every originally issued valid command in a chronological path. -/
theorem sharedEvalRecordsOfAdaptivePath_with (next : Transcript → Str) (first count : ℕ) (hFit : first+count ≤ rounds)
    (path : Path (fullProver M P gates reports rounds) (P.steps.length+first) count) (history : Transcript)
    (command : Fin count → SharedEvalCommand P.n gates)
    (hCommand : ∀ i,
      let row := (adaptiveRecords (fullProver M P gates reports rounds) next (P.steps.length+first) count path history)[i.val]'(by
        rw [adaptiveRecords_length]; exact i.isLt)
      row.2.1 = evalProgram P.n gates reports (command i).circuit (command i).dataFits)
    (certified : ℕ → SharedEvalCommand P.n gates → Prop) (hCert : ∀ i, certified (first+i.val) (command i)) :
    ∃ records : List (Fin rounds × SharedEvalRecord P.n gates reports),
      adaptiveRecords (fullProver M P gates reports rounds) next (P.steps.length+first) count path history =
        records.map (sharedEvalLiteralRecord M P gates reports rounds) ∧
      records.Pairwise (fun a b => a.1 < b.1) ∧ ∀ r ∈ records, certified r.1.val r.2.toCommand := by
  let Q := fullProver M P gates reports rounds
  let rows := adaptiveRecords Q next (P.steps.length+first) count path history
  have hLength : rows.length = count := adaptiveRecords_length Q next _ _ path history
  let row (i : Fin count) := rows[i.val]'(by rw [hLength]; exact i.isLt)
  let ordinal (i : Fin count) : Fin rounds := ⟨first+i.val,by have := i.isLt; omega⟩
  have hStep (i : Fin count) : (row i).1 = Q.steps[P.steps.length+(ordinal i).val]? ∧ (row i).2.2.length = reports := by
    have hRow : rows[i.val]? = some (row i) := List.getElem?_eq_getElem (by rw [hLength]; exact i.isLt)
    obtain ⟨hStep,_,hLen⟩ := adaptiveRecords_at Q next (P.steps.length+first) count path history i.val (row i) hRow
    have hEq : P.steps.length+first+i.val = P.steps.length+(ordinal i).val := by dsimp only [ordinal]; omega
    change (row i).1 = Q.steps[P.steps.length+first+i.val]? at hStep
    change (row i).2.2.length = ((row i).1.map fun s => s.outW.length).getD 0 at hLen
    rw [hEq] at hStep
    exact ⟨hStep,hLen.trans ((congrArg (fun r : Option (RoundStep Q.n) => (r.map fun s => s.outW.length).getD 0) hStep).trans
      (literalStep_reportLength M P gates reports rounds (ordinal i)))⟩
  let parsed (i : Fin count) (r : Fin reports) := (row i).2.2.getD r.val false
  let record (i : Fin count) : Fin rounds × SharedEvalRecord P.n gates reports :=
    (ordinal i,⟨(command i).circuit,(command i).dataFits,(command i).gatesFit,parsed i⟩)
  refine ⟨List.ofFn record,?_,?_,?_⟩
  · apply List.ext_getElem
    · rw [hLength,List.length_map,List.length_ofFn]
    · intro j hj hJ
      let i : Fin count := ⟨j,by rwa [hLength] at hj⟩
      have hRaw : List.ofFn (parsed i) = (row i).2.2 := by
        apply List.ext_getElem
        · rw [List.length_ofFn,(hStep i).2]
        · intro k hk hK
          rw [List.getElem_ofFn]
          change ((row i).2.2).getD k false = _
          rw [List.getD_eq_getElem _ _ hK]
      rw [List.getElem_map,List.getElem_ofFn]
      change row i = (Q.steps[P.steps.length+(ordinal i).val]?,
        evalProgram P.n gates reports (command i).circuit (command i).dataFits,List.ofFn (parsed i))
      rw [hRaw,← (hStep i).1,← hCommand i]
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h
    simp only [List.getElem_ofFn]
    change first+i < first+j
    omega
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hCert i

theorem sharedEvalRecordsOfAdaptivePath (next : Transcript → Str) (first count : ℕ) (hFit : first+count ≤ rounds)
    (path : Path (fullProver M P gates reports rounds) (P.steps.length+first) count) (history : Transcript)
    (command : Fin count → SharedEvalCommand P.n gates)
    (hCommand : ∀ i,
      let row := (adaptiveRecords (fullProver M P gates reports rounds) next (P.steps.length+first) count path history)[i.val]'(by
        rw [adaptiveRecords_length]; exact i.isLt)
      row.2.1 = evalProgram P.n gates reports (command i).circuit (command i).dataFits) :
    ∃ records : List (Fin rounds × SharedEvalRecord P.n gates reports),
      adaptiveRecords (fullProver M P gates reports rounds) next (P.steps.length+first) count path history =
        records.map (sharedEvalLiteralRecord M P gates reports rounds) ∧
      records.Pairwise (fun a b => a.1 < b.1) := by
  obtain ⟨records,hRows,hOrder,_⟩ := sharedEvalRecordsOfAdaptivePath_with M P gates reports rounds next first count hFit
    path history command hCommand (fun _ _ => True) (fun _ => trivial)
  exact ⟨records,hRows,hOrder⟩

end

end QSampVerif.NativeEvalProgram
