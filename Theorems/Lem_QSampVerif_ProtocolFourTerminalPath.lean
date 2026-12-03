import Theorems.Lem_QSampVerif_ProtocolFourTerminalRoster
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalExecution

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4100000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript
open HNTest.NativeMeasurement

/-- Arbitrary earlier transcript segments preserve the untouched
interpreter workspace of any later scheduled command. -/
theorem appendSharedPipeline_workspace_segment (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (j : Fin rounds) (next : Transcript → Str) (start count : ℕ)
    (hBefore : start+count ≤ P.steps.length+j.val)
    (path : Path (appendSharedPipeline A P d hData rounds) start count) (past : Transcript)
    (ψ : QState (appendSharedPipeline A P d hData rounds).n) :
    let R := sharedPipelineAt A P d hData rounds j
    R.WorkspaceZero A ψ →
    R.WorkspaceZero A (adaptivePath (appendSharedPipeline A P d hData rounds) next start count path past ψ).2 := by
  intro R hReady
  induction count generalizing start past ψ with
  | zero => exact hReady
  | succ count ih =>
    obtain ⟨q,rest⟩ := path
    let Q := appendSharedPipeline A P d hData rounds
    let step := Q.steps[start]?
    let msg := next past
    let raw := reply step q
    have h := appendSharedPipeline_workspace_before A P d hData rounds j start (by omega) msg raw ψ hReady
    change R.WorkspaceZero A (rawResponse step msg raw ψ) at h
    erw [rawResponse_reply step msg q ψ] at h
    exact ih (start+1) (by omega) rest (past++[(msg,raw)]) (response step msg ψ q) h

/-- A literal accepted Four path started just after disclosure leaves
every later decoration workspace available, irrespective of its report. -/
theorem sharedEvalWorkspace_after_four {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports total count : ℕ) (next : Transcript → Str) (past : Transcript)
    (ψ : QState P.n) (j : Fin total) (hBefore : count ≤ j.val)
    (path : Path (appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl total)
      (P.steps.length+0) count) :
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl total
    let work := total*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    (sharedEvalPlacement M P gates reports total j).WorkspaceZero M.toTM2ComputableAux
      (adaptivePath full next (P.steps.length+0) count path past (appendZeroState ψ work)).2 := by
  exact appendSharedPipeline_workspace_segment M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports)
    rfl total j next (P.steps.length+0) count (by omega) path past _
    (sharedEval_initialWorkspace M P gates reports total ψ j)

end QSampVerif.NativeEvalProgram

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeRoundSerializer NativeProgramEncoding
open Distillation NativeFixedTranscript QSampVerif.NativeEvalProgram
open scoped Classical

namespace FourRosterReplay

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The exact shared-core action of a terminal decoration has no
measurement factor. The two CNOTs act on the original surviving root. -/
theorem terminalCoreStep (i : Fin (gadgetTerminalJobIndices jobs).length) (hg : 2*(3*7^v) ≤ gates)
    (ψ : QState ambient) : sharedEvalCoreStep ψ (R.gadgetSharedRecord i hg) =
      runLayered (gadgetTerminalCircuit v (R.gadgetPlace i)) ψ := by
  let idEmb : Fin ambient ↪ Fin ambient := Fin.castLEEmb le_rfl
  have hPlace : (R.gadgetPlace i).trans idEmb = R.gadgetPlace i := Function.Embedding.ext fun _ => rfl
  funext x
  change (if desiredReport (reports := reports) ([] : List (Fin ambient)) (x ∘ idEmb) = (fun _ => false) then
    runLayered (Steane.embedCircuit idEmb (gadgetTerminalCircuit v (R.gadgetPlace i))) ψ x else 0) = _
  have hZero : desiredReport (reports := reports) ([] : List (Fin ambient)) (x ∘ idEmb) = (fun _ => false) := rfl
  rw [if_pos hZero,gadgetTerminalCircuit_embed,hPlace]

/-- The whole no-report decoration segment has the same weight and exact
physical action as the literal ordered terminal CNOT circuit. -/
theorem terminalCoreFold (hg : 2*(3*7^v) ≤ gates) (ψ : QState ambient) :
    let I := Fin (gadgetTerminalJobIndices jobs).length
    let C : Layered ambient := (List.ofFn fun i : I => gadgetTerminalCircuit v (R.gadgetPlace i)).flatten
    let out := (List.ofFn fun i : I => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep ψ
    out = runLayered C ψ ∧ bornWeight out = bornWeight ψ := by
  intro I C out
  have h (is : List I) (ρ : QState ambient) :
      (is.map fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep ρ =
        runLayered (is.flatMap fun i => gadgetTerminalCircuit v (R.gadgetPlace i)) ρ := by
    induction is generalizing ρ with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,List.foldl_cons,List.flatMap_cons,terminalCoreStep,ih,runLayered,List.foldl_append]
  have hOut : out = runLayered C ψ := by
    have he := h (List.ofFn (id : I → I)) ψ
    simpa only [List.map_ofFn,Function.comp_id,List.flatMap_def,C,out] using he
  exact ⟨hOut,hOut ▸ runLayered_preserves_born_weight C ψ⟩

end FourRosterReplay

end QSampVerif.HNTest.NativeMeasurement
