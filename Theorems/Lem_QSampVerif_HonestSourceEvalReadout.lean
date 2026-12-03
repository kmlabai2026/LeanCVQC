import Theorems.Lem_QSampVerif_HonestSourceEvalCorrectness
import Theorems.Lem_QSampVerif_NativeEvalProgramSupport

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram NativeProgramEncoding

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

private theorem firstStep_run_initial (d : RoundBounds) (packet : Str) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) =
      runLayered (Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A)) (d.initialState A packet) := by
  dsimp only
  let A := M.toTM2ComputableAux
  rw [d.firstStep_run A packet (zeroState (d.width A))]
  have hAppend (a b : Layered (d.width A)) (v : QState (d.width A)) :
      runLayered (a ++ b) v = runLayered b (runLayered a v) := List.foldl_append ..
  simp only [RoundBounds.initialState, RoundBounds.prepare, hAppend, fixedReportCircuit_run]
  rfl

/-- Every live output configuration of the first response belongs to the
installed Eval program and has clean interpreter workspace. -/
theorem firstStep_installed (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit)
    (x : Qubits (d.width M.toTM2ComputableAux)) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x ≠ 0 →
      installed (d.pipeline.layout A) (evalWord E hFit) (evalRoute d.pipeline.reports E hFit) (x ∘ d.evalBank A) := by
  classical
  let A := M.toTM2ComputableAux
  let L := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let ψ := fun z => d.initialState A packet (Steane.replaceBits (d.evalBank A) x z)
  let ξ := runLayered (W.preparation d.pipeline.fits p) ψ
  obtain ⟨_, _, hPrep, _⟩ := firstStep_eval_amplitude M d packet hPacket hTime hCap E hFit hG hRaw
  dsimp only
  intro hx
  rw [firstStep_run_initial M d packet, Steane.runEmbedded_apply] at hx
  have hf : runLayered (d.pipeline.circuit A) ψ = runLayered (circuit L) ξ := by
    simp only [PipelineBounds.circuit, CompilerWires.circuit, CompilerWires.preparation, ξ, runLayered,
      List.foldl_append]
    rfl
  change runLayered (d.pipeline.circuit A) ψ (x ∘ d.evalBank A) ≠ 0 at hx
  rw [hf] at hx
  refine circuit_installed ξ (fun z hz => ?_) (x ∘ d.evalBank A) hx
  have h := hPrep x z hz
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A live report is the original Eval output bits in their original order,
followed by zeros up to the fixed public report length. -/
theorem firstStep_report (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit)
    (x : Qubits (d.width M.toTM2ComputableAux)) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    let e := (Fin.castLEEmb hFit).trans ((dataWire (d.pipeline.layout A)).trans (d.evalBank A))
    runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x ≠ 0 →
      P.outW.map x = List.ofFn (fun s : Fin d.pipeline.reports => ((E.outW[s.val]?).map (x ∘ e)).getD false) := by
  classical
  let A := M.toTM2ComputableAux
  let L := d.pipeline.layout A
  let e := (Fin.castLEEmb hFit).trans (dataWire L)
  let y := x ∘ d.evalBank A
  dsimp only
  intro hx
  have ready := firstStep_installed M d packet hPacket hTime hCap E hFit hG hRaw x hx
  obtain ⟨_, _, _, hAmp⟩ := firstStep_eval_amplitude M d packet hPacket hTime hCap E hFit hG hRaw
  have hRun := hAmp x ready.1 ready.2.1 ready.2.2.1 ready.2.2.2
  have hBits : y ∘ reportWire L = fun s => ((E.outW[s.val]?).map (y ∘ e)).getD false := by
    by_contra h
    have h' : ¬ ((x ∘ d.evalBank M.toTM2ComputableAux) ∘ reportWire (d.pipeline.layout M.toTM2ComputableAux) =
        fun s => ((E.outW[s.val]?).map ((x ∘ d.evalBank M.toTM2ComputableAux) ∘
          ((Fin.castLEEmb hFit).trans (dataWire (d.pipeline.layout M.toTM2ComputableAux))))).getD false) := h
    rw [if_neg h'] at hRun
    exact hx hRun
  change (List.ofFn (d.reportWires A)).map x = _
  rw [List.map_ofFn]
  exact congrArg List.ofFn hBits

/-- The undersized fallback produces the fixed all-zero ciphertext report on
every live branch of the concrete source step. -/
theorem firstStep_dummyReport (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (hRaw : f (d.headerCode ++ packet) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports dummyEval (Nat.zero_le _))
    (x : Qubits (d.width M.toTM2ComputableAux)) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x ≠ 0 →
      P.outW.map x = List.replicate d.pipeline.reports false := by
  dsimp only
  intro hx
  rw [firstStep_report M d packet hPacket hTime hCap dummyEval (Nat.zero_le _) (Nat.zero_le _) hRaw x hx]
  simp

end

end QSampVerif.HonestSourceEval
