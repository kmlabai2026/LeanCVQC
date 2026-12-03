import Theorems.Lem_QSampVerif_NativeSharedAdaptiveOutput

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

theorem adaptiveRecords_length (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (path : Path P start count) (history : Transcript) : (adaptiveRecords P next start count path history).length = count := by
  induction count generalizing start history with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,tail⟩ := path
    simp only [adaptiveRecords,List.length_cons,ih]

private theorem reply_length {n : ℕ} (step : Option (RoundStep n)) (a : Outcome step) :
    (reply step a).length = (step.map fun s => s.outW.length).getD 0 := by
  cases step with
  | none => rfl
  | some s => exact List.length_ofFn

/-- Every recorded reply has the actual output-register length of the
same original prover round in the adaptive trajectory. -/
theorem adaptiveRecords_stepAt (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (path : Path P start count) (history : Transcript) (j : Fin count) :
    let row := (adaptiveRecords P next start count path history)[j.val]'(by rw [adaptiveRecords_length]; exact j.isLt)
    row.1 = P.steps[start+j.val]? ∧ row.2.2.length = (row.1.map (fun step => step.outW.length)).getD 0 := by
  induction count generalizing start history with
  | zero => exact j.elim0
  | succ k ih =>
    obtain ⟨a,tail⟩ := path
    let step := P.steps[start]?
    let word := (next history,reply step a)
    cases j using Fin.cases with
    | zero =>
      change step = P.steps[start+0]? ∧ (reply step a).length = (step.map fun s => s.outW.length).getD 0
      constructor
      · simp [step]
      · exact reply_length step a
    | succ j =>
      have h := ih (start+1) tail (history++[word]) j
      have hIndex : start+1+j.val = start+j.succ.val := by simp only [Fin.val_succ]; omega
      rw [hIndex] at h
      exact h

end QSampVerif.NativeFixedTranscript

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
  let Q := fullProver M P gates reports rounds
  let rows := adaptiveRecords Q next (P.steps.length+first) count path history
  have hLength : rows.length = count := adaptiveRecords_length Q next _ _ path history
  let row (i : Fin count) := rows[i.val]'(by rw [hLength]; exact i.isLt)
  let ordinal (i : Fin count) : Fin rounds := ⟨first+i.val,by have := i.isLt; omega⟩
  have hStep (i : Fin count) : (row i).1 = Q.steps[P.steps.length+(ordinal i).val]? ∧ (row i).2.2.length = reports := by
    obtain ⟨hStep,hLen⟩ := adaptiveRecords_stepAt Q next (P.steps.length+first) count path history i
    have hEq : P.steps.length+first+i.val = P.steps.length+(ordinal i).val := by dsimp only [ordinal]; omega
    change (row i).1 = Q.steps[P.steps.length+first+i.val]? at hStep
    change (row i).2.2.length = ((row i).1.map fun s => s.outW.length).getD 0 at hLen
    rw [hEq] at hStep
    exact ⟨hStep,hLen.trans ((congrArg (fun r : Option (RoundStep Q.n) => (r.map fun s => s.outW.length).getD 0) hStep).trans
      (literalStep_reportLength M P gates reports rounds (ordinal i)))⟩
  let parsed (i : Fin count) (r : Fin reports) := (row i).2.2.getD r.val false
  let record (i : Fin count) : Fin rounds × SharedEvalRecord P.n gates reports :=
    (ordinal i,⟨(command i).circuit,(command i).dataFits,(command i).gatesFit,parsed i⟩)
  refine ⟨List.ofFn record,?_,?_⟩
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

end

end QSampVerif.NativeEvalProgram
