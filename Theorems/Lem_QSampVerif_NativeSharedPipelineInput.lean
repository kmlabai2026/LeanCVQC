import Theorems.Lem_QSampVerif_NativeSharedPipelineSchedule
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeProgramEncoding
open NativeRoundSerializer NativeFixedTranscript BoundedStackExecution

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The verifier sends the two encoded Eval fields. The padded machine
extracts both fields and writes their concatenation for the native loader. -/
theorem evalProgramDecoder_exists : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n gates reports E hFit) = rawEvalProgram n gates reports E hFit := by
  obtain ⟨gate,hGate,he⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨report,hReport,hr⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => gate w ++ report w,hGate.append hReport,?_⟩
  intro n gates reports E hFit
  let g := gateProgram (evalWord E hFit) gates
  let r := readoutProgram (E.outW.map (Fin.castLEEmb hFit)) reports
  change gate (tup (List.ofFn (![g,r] : Fin 2 → Str))) ++ report (tup (List.ofFn (![g,r] : Fin 2 → Str))) = g++r
  rw [he,hr]
  rfl

/-- The physical verifier message length follows from the public record counts
and includes both self-delimiting fields. -/
theorem evalProgram_inputLength (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n) :
    (evalProgram n gates reports E hFit).length = 2*(gates*NativeProgramCode.recordWidth n + reports*n)+2 := by
  simp only [evalProgram,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
    selfDelim_length,gateProgram_ofFn,readoutProgram_ofFn,List.length_ofFn]
  omega

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

noncomputable section

/-- The shared data is the original leading bank. -/
def SharedPipelinePlacement.core (R : SharedPipelinePlacement A) : Fin R.bounds.data ↪ Fin R.ambient :=
  Fin.castLEEmb (R.afterData.trans (Nat.le_trans (Nat.le_add_right ..) R.fits))

theorem SharedPipelinePlacement.dataWire_eq_core (R : SharedPipelinePlacement A) :
    (dataWire (R.bounds.layout A)).trans (R.wires A) = R.core A := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  exact R.dataWire_val A i

/-- In the placed interpreter, every position outside its preserved data
register falls in the current round's allocated workspace interval. -/
theorem SharedPipelinePlacement.workspace_bounds (R : SharedPipelinePlacement A) (i : Fin (R.bounds.width A))
    (hi : i ∉ Set.range (dataWire (R.bounds.layout A))) :
    R.fresh ≤ (R.wires A i).val ∧ (R.wires A i).val < R.fresh+(R.bounds.width A-R.bounds.data) := by
  let d := R.bounds
  let c := d.compilerWidth A
  have hOutside : ¬(c ≤ i.val ∧ i.val < c+d.data) := by
    rintro ⟨hl,hr⟩
    have hInd : i.val-c < d.data := by omega
    exact hi ⟨⟨i.val-c,hInd⟩,Fin.ext (by change c+(i.val-c) = i.val; omega)⟩
  have hFit : c+d.data ≤ d.width A := by
    have he : d.data ≤ d.evalWidth := by
      change d.data ≤ NativeProgramCode.width d.data d.gates + (NativeProgrammableReadout.width d.data d.reports - d.data)
      change d.data ≤ d.data+d.gates*NativeProgramCode.recordWidth d.data+NativeProgramCode.recordWidth d.data+5+_
      omega
    exact Nat.add_le_add_left he _
  have hI : i.val < d.width A := i.isLt
  change R.fresh ≤ (if i.val < c then R.fresh+i.val else if i.val < c+d.data then i.val-c
    else R.fresh+(i.val-d.data)) ∧ (if i.val < c then R.fresh+i.val else if i.val < c+d.data then i.val-c
    else R.fresh+(i.val-d.data)) < R.fresh+(d.width A-d.data)
  by_cases hc : i.val < c
  · rw [if_pos hc]
    omega
  · have hb : ¬i.val < c+d.data := fun h => hOutside ⟨Nat.le_of_not_gt hc,h⟩
    rw [if_neg hc,if_neg hb]
    omega

/-- Execute a native round in its exact ordered embedding. The original
amplitudes outside that embedding remain as spectator coordinates in each
conditional raw-report branch. -/
theorem rawResponse_remapStep_apply {n ambient : ℕ} (e : Fin n ↪ Fin ambient) (s : RoundStep n)
    (msg raw : Str) (ψ : QState ambient) (x : Qubits ambient) :
    rawResponse (some (remapStep e s)) msg raw ψ x =
      rawResponse (some s) msg raw (fun y => ψ (Steane.replaceBits e x y)) (x ∘ e) := by
  let moved := remapStep e s
  have hRead : moved.outW.map x = s.outW.map (x ∘ e) := List.map_map ..
  have hCircuit : runLayered moved.circ (loadX moved.inW (padEnc msg) ψ) x =
      runLayered s.circ (loadX s.inW (padEnc msg) (fun y => ψ (Steane.replaceBits e x y))) (x ∘ e) := by
    dsimp only [moved,remapStep]
    rw [singletonLayers_run,Steane.runEmbedded_apply,loadX_embedded]
  change (if moved.outW.map x = raw then runLayered moved.circ (loadX moved.inW (padEnc msg) ψ) x else 0) = _
  rw [hRead,hCircuit]
  rfl

/-- At each literal suffix index the appended prover executes that exact
embedded pipeline round. -/
theorem appendSharedPipeline_step_at (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (i : Fin rounds) :
    (appendSharedPipeline A P d hData rounds).steps[P.steps.length+i.val]? =
      some ((sharedPipelineAt A P d hData rounds i).step A) := by
  let before := P.steps.map (widenPipelinePrefixStep (Nat.le_add_right P.n (rounds*(d.width A-d.data))))
  let tail (j : Fin rounds) : RoundStep (P.n+rounds*(d.width A-d.data)) := (sharedPipelineAt A P d hData rounds j).step A
  have hLen : before.length = P.steps.length := List.length_map _
  have hOf : (List.ofFn tail)[i.val]? = some (tail i) := by
    rw [List.getElem?_ofFn,dif_pos i.isLt]
  change (before ++ List.ofFn tail)[P.steps.length+i.val]? = _
  rw [List.getElem?_append_right (by rw [hLen]; omega),hLen,Nat.add_sub_cancel_left]
  exact hOf

end

end QSampVerif.NativeEvalProgram
