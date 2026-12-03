import Theorems.Lem_QSampVerif_NativeSharedPipelineWorkspace
import Theorems.Lem_QSampVerif_NativeSharedPipelineBounds

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer
open Turing NativeProgramEncoding BoundedStackExecution Steane
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem flatten_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (embedCircuit e c).flatten = c.flatten.map (embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    change l.map (embedInstr e) ++ (embedCircuit e rest).flatten = (l ++ rest.flatten).map (embedInstr e)
    rw [ih,List.map_append]

private theorem embedCircuit_twice {k n m : ℕ} (e : Fin k ↪ Fin n) (g : Fin n ↪ Fin m) (c : Layered k) :
    embedCircuit g (embedCircuit e c) = embedCircuit (e.trans g) c := by
  simp only [embedCircuit,List.map_map]
  apply List.map_congr_left
  intro l _
  rw [Function.comp_apply,List.map_map]
  exact List.map_congr_left fun i _ => by cases i <;> rfl

private theorem embedSelf (n : ℕ) (i : Instr n) :
    embedInstr (Fin.castLEEmb (le_rfl : n ≤ n)) i = i := by
  cases i <;> rfl

private theorem paddedWord {n : ℕ} (E : EvalCircuit) (hFit : E.N ≤ n) :
    evalWord (fullEval (embedCircuit (Fin.castLEEmb hFit) E.circ) (E.outW.map (Fin.castLEEmb hFit))) le_rfl =
      evalWord E hFit := by
  change (embedCircuit (Fin.castLEEmb hFit) E.circ).flatten.map (embedInstr (Fin.castLEEmb le_rfl)) =
    E.circ.flatten.map (embedInstr (Fin.castLEEmb hFit))
  rw [flatten_embed]
  simp only [List.map_map,Function.comp_def,embedSelf]

private theorem paddedRead {n : ℕ} (E : EvalCircuit) (hFit : E.N ≤ n) :
    ((E.outW.map (Fin.castLEEmb hFit)).map (Fin.castLEEmb (le_rfl : n ≤ n))) = E.outW.map (Fin.castLEEmb hFit) := by
  rw [List.map_map]
  rfl

/-- Widening the circuit to the public data width preserves the literal
verifier packet and its exact decoded payload. -/
theorem evalProgram_widen {n : ℕ} (gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n) :
    let E' := fullEval (embedCircuit (Fin.castLEEmb hFit) E.circ) (E.outW.map (Fin.castLEEmb hFit))
    evalProgram n gates reports E' le_rfl = evalProgram n gates reports E hFit ∧
      rawEvalProgram n gates reports E' le_rfl = rawEvalProgram n gates reports E hFit := by
  intro E'
  exact ⟨by unfold evalProgram; rw [paddedWord,paddedRead],by unfold rawEvalProgram; rw [paddedWord,paddedRead]⟩

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The direct circuit branch on the original ordered Eval wires, with the
fixed public report width used by the surrounding protocol. -/
def SharedPipelinePlacement.evalCircuitBranch (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (ψ : QState R.ambient)
    (reply : Qubits R.bounds.reports) : QState R.ambient :=
  let e := (Fin.castLEEmb hFit).trans (R.core M.toTM2ComputableAux)
  fun x => if desiredReport E.outW (x ∘ e) = reply then runLayered (embedCircuit e E.circ) ψ x else 0

private theorem evalBranch_widen (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (ψ : QState R.ambient) (reply : Qubits R.bounds.reports) :
    R.evalBranch M (embedCircuit (Fin.castLEEmb hFit) E.circ) (E.outW.map (Fin.castLEEmb hFit)) ψ reply =
      R.evalCircuitBranch M E hFit ψ reply := by
  funext x
  let e := Fin.castLEEmb hFit
  let g := R.core M.toTM2ComputableAux
  have hReport : desiredReport (reports := R.bounds.reports) (E.outW.map e) (x ∘ g) =
      desiredReport E.outW (x ∘ e.trans g) := by
    funext i
    simp only [desiredReport,List.getElem?_map,Option.map_map]
    rfl
  unfold SharedPipelinePlacement.evalBranch SharedPipelinePlacement.evalCircuitBranch
  rw [hReport,embedCircuit_twice]

theorem SharedPipelinePlacement.rawResponse_literal_eval_xor (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (hGates : E.circ.flatten.length ≤ R.bounds.gates)
    (hDecoder : ∀ (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n gates reports E hFit) = rawEvalProgram n gates reports E hFit)
    (hBounds : R.bounds = sharedEvalBounds M R.bounds.data R.bounds.gates R.bounds.reports)
    (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports E hFit
    ∃ mask : Qubits R.ambient,
      (∀ j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → mask j = false) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (fun j => xor (x j) (mask j)) =
          R.evalCircuitBranch M E hFit ψ reply x := by
  intro A msg
  let d := R.bounds
  let c := embedCircuit (Fin.castLEEmb hFit) E.circ
  let r := E.outW.map (Fin.castLEEmb hFit)
  let E' := fullEval c r
  have hGates' : c.flatten.length ≤ d.gates := by
    simpa only [c,flatten_embed,List.length_map] using hGates
  have hClock : M.time.eval (evalProgram d.data d.gates d.reports E' le_rfl).length ≤ d.time := by
    rw [show d.time = (sharedEvalBounds M d.data d.gates d.reports).time from congrArg PipelineBounds.time hBounds]
    exact (sharedEvalBounds_compiler_fits M d.data d.gates d.reports E' le_rfl).1
  have hCap : (evalProgram d.data d.gates d.reports E' le_rfl).length + d.time * E261Clock.pushMax M.tm.m ≤ d.cap := by
    rw [show d.time = (sharedEvalBounds M d.data d.gates d.reports).time from congrArg PipelineBounds.time hBounds,
      show d.cap = (sharedEvalBounds M d.data d.gates d.reports).cap from congrArg PipelineBounds.cap hBounds]
    exact (sharedEvalBounds_compiler_fits M d.data d.gates d.reports E' le_rfl).2
  obtain ⟨mask,hOutside,hFlip⟩ := R.rawResponse_eval_xor M c r hGates'
    (hDecoder d.data d.gates d.reports E' le_rfl) hClock hCap reply
  refine ⟨mask,hOutside,?_⟩
  intro ψ hReady x
  have h := hFlip ψ hReady x
  erw [(evalProgram_widen d.gates d.reports E hFit).1,evalBranch_widen] at h
  exact h

theorem SharedPipelinePlacement.rawResponse_literal_eval_equiv (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (hGates : E.circ.flatten.length ≤ R.bounds.gates)
    (hDecoder : ∀ (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n gates reports E hFit) = rawEvalProgram n gates reports E hFit)
    (hBounds : R.bounds = sharedEvalBounds M R.bounds.data R.bounds.gates R.bounds.reports)
    (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports E hFit
    ∃ flip : Equiv.Perm (Qubits R.ambient),
      (∀ x j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → flip x j = x j) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (flip x) =
          R.evalCircuitBranch M E hFit ψ reply x := by
  intro A msg
  obtain ⟨mask,hMask,hLaw⟩ := R.rawResponse_literal_eval_xor M E hFit hGates hDecoder hBounds reply
  refine ⟨(xorMask_involutive mask).toPerm,?_ ,hLaw⟩
  intro x j hj
  change xor (x j) (mask j) = x j
  rw [hMask j hj,Bool.xor_false]

/-- At a literal appended round, every preceding transcript branch starts
with a fresh interval. Its raw report weight is exactly the direct Eval
measurement weight on the original core. -/
theorem appendSharedEvalPipeline_literal_weight_on_path (P : Prover) (gates reports rounds : ℕ)
    (i : Fin rounds) (next : Transcript → Str)
    (a : Path (appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds)
      0 (P.steps.length+i.val))
    (E : EvalCircuit) (hFit : E.N ≤ P.n) (hGates : E.circ.flatten.length ≤ gates)
    (hDecoder : ∀ (n g r : ℕ) (F : EvalCircuit) (hF : F.N ≤ n),
      f (evalProgram n g r F hF) = rawEvalProgram n g r F hF)
    (reply : Qubits reports) :
    let A := M.toTM2ComputableAux
    let d := sharedEvalBounds M P.n gates reports
    let Q := appendSharedPipeline A P d rfl rounds
    let R := sharedPipelineAt A P d rfl rounds i
    let before := adaptivePath Q next 0 (P.steps.length+i.val) a [] (zeroState Q.n)
    next before.1 = evalProgram P.n gates reports E hFit →
      bornWeight (rawResponse Q.steps[P.steps.length+i.val]? (next before.1) (List.ofFn reply) before.2) =
      bornWeight (R.evalCircuitBranch M E hFit before.2 reply) := by
  intro A d Q R before hNext
  have hAt := appendSharedPipeline_step_at A P d rfl rounds i
  have hReady : R.WorkspaceZero A before.2 := appendSharedPipeline_workspace_on_path A P d rfl rounds i next a
  obtain ⟨flip,_,hFlip⟩ := R.rawResponse_literal_eval_equiv M E hFit hGates hDecoder rfl reply
  have hLaw := hFlip before.2 hReady
  erw [hAt,hNext]
  unfold bornWeight
  exact (Fintype.sum_equiv flip _ _ fun x => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hLaw x).symm).symm

end

end QSampVerif.NativeEvalProgram
