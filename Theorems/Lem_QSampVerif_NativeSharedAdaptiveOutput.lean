import Theorems.Lem_QSampVerif_NativeSharedPipelineReplay

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open scoped Classical

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- An interpreted report record names the original scheduled prover step
and retains the exact verifier message and complete raw report. -/
def sharedEvalLiteralRecord (r : Fin rounds × SharedEvalRecord P.n gates reports) :
    RoundRecord (sharedEvalWidth M P gates reports rounds) :=
  let v := r.2
  ((fullProver M P gates reports rounds).steps[P.steps.length+r.1.val]?,
    evalProgram P.n gates reports v.circuit v.dataFits,List.ofFn v.reply)

theorem sharedEvalLiteralRecord_replay (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (ψ : QState (sharedEvalWidth M P gates reports rounds)) :
    (records.map (sharedEvalLiteralRecord M P gates reports rounds)).foldl replayRecord ψ =
      records.foldl (sharedEvalReplayStep M P gates reports rounds) ψ := by
  induction records generalizing ψ with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.map_cons,List.foldl_cons,ih]
    have h := sharedEvalReplayStep_literal M P gates reports rounds ψ r
    exact congrArg (tail.foldl (sharedEvalReplayStep M P gates reports rounds)) h.symm

/-- A reachable adaptive branch and its direct physical Eval branch have
the same Born mass once their literal messages and raw reports agree. -/
theorem sharedEvalAdaptivePath_weight (next : Transcript → Str) (start count : ℕ)
    (path : Path (fullProver M P gates reports rounds) start count) (history : Transcript)
    (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hRecord : adaptiveRecords (fullProver M P gates reports rounds) next start count path history =
      records.map (sharedEvalLiteralRecord M P gates reports rounds))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1))
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux ψ)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let leaf := adaptivePath (fullProver M P gates reports rounds) next start count path history ψ
    leaf.1 = history ++ (records.map (sharedEvalLiteralRecord M P gates reports rounds)).map Prod.snd ∧
    bornWeight leaf.2 = bornWeight (records.foldl (sharedEvalDirectStep M P gates reports rounds) ψ) := by
  intro leaf
  have hPath := adaptivePath_eq_replay (fullProver M P gates reports rounds) next start count path history ψ
  change leaf = (history ++ (adaptiveRecords (fullProver M P gates reports rounds) next start count path history).map Prod.snd,
    (adaptiveRecords (fullProver M P gates reports rounds) next start count path history).foldl replayRecord ψ) at hPath
  rw [hRecord,sharedEvalLiteralRecord_replay M P gates reports rounds] at hPath
  rw [hPath]
  exact ⟨rfl,sharedEvalReplay_weight M P gates reports rounds records hOrder ψ hClean hDecoder⟩

/-- The fixed-tape output probability is an exact sum of direct physical
circuit path weights. Only accepted paths require a valid Eval record
schedule. A rejected path contributes zero regardless of later commands. -/
theorem sharedEvalAdaptiveAcceptedOutput_eq (next : Transcript → Str) (decision : Transcript → Option Str)
    (output : Str) (start count : ℕ) (history : Transcript)
    (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (records : Path (fullProver M P gates reports rounds) start count → List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hRecords : ∀ path : Path (fullProver M P gates reports rounds) start count,
      let leaf := adaptivePath (fullProver M P gates reports rounds) next start count path history ψ
      decision leaf.1 = some output →
        adaptiveRecords (fullProver M P gates reports rounds) next start count path history =
          (records path).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records path).Pairwise (fun a b => a.1 < b.1) ∧
        (∀ r ∈ records path, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux ψ))
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    runFrom (adaptiveParty next decision) (fullProver M P gates reports rounds) (some output) start count history ψ =
      ∑ path : Path (fullProver M P gates reports rounds) start count,
        let leaf := adaptivePath (fullProver M P gates reports rounds) next start count path history ψ
        if decision leaf.1 = some output then bornWeight ((records path).foldl (sharedEvalDirectStep M P gates reports rounds) ψ) else 0 := by
  rw [runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro path _
  let leaf := adaptivePath (fullProver M P gates reports rounds) next start count path history ψ
  change (if decision leaf.1 = some output then bornWeight leaf.2 else 0) = _
  by_cases h : decision leaf.1 = some output
  · rw [if_pos h,if_pos h]
    obtain ⟨hRecord,hOrder,hClean⟩ := hRecords path h
    exact (sharedEvalAdaptivePath_weight M P gates reports rounds next start count path history ψ (records path)
      hRecord hOrder hClean hDecoder).2
  · rw [if_neg h,if_neg h]

end

end QSampVerif.NativeEvalProgram
