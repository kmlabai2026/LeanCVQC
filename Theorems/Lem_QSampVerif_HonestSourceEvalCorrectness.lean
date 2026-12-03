import Theorems.Lem_QSampVerif_HonestSourceEvalRound
import Theorems.Lem_QSampVerif_NativeEvalPreparation

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram NativeProgramEncoding NativeProgramInterpreter

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The state after loading the first verifier message and preparing the shared
EPR pairs, before running the classical-to-quantum Eval pipeline. -/
def RoundBounds.initialState (d : RoundBounds) (packet : Str) : QState (d.width A) :=
  runLayered (d.prepare A)
    (loadX (List.ofFn (d.packetWires A)) (padEnc packet) (zeroState (d.width A)))

private theorem compiler_outside_input (d : RoundBounds) (i : Fin (d.pipeline.compilerWidth A))
    (j : Fin d.source.k) : d.quantumInput A j ≠ d.evalBank A ((d.pipeline.compilerWires A).localBank i) := by
  intro h
  have he := congrArg Fin.val h
  change d.pipeline.compilerWidth A + j.val = i.val at he
  have hi := i.isLt
  omega

private theorem gate_after_data (d : RoundBounds) (j : Fin (NativeProgramCode.width d.pipeline.data d.pipeline.gates))
    (hj : d.pipeline.data ≤ j.val) :
    d.pipeline.compilerWidth A + d.pipeline.data ≤ ((d.pipeline.layout A).program j).val := by
  change d.pipeline.compilerWidth A + d.pipeline.data ≤ d.pipeline.compilerWidth A + j.val
  omega

private theorem readout_after_data (d : RoundBounds)
    (j : Fin (NativeProgrammableReadout.width d.pipeline.data d.pipeline.reports))
    (hj : d.pipeline.data ≤ j.val) :
    d.pipeline.compilerWidth A + d.pipeline.data ≤ ((d.pipeline.layout A).readout j).val := by
  change d.pipeline.compilerWidth A + d.pipeline.data ≤ d.pipeline.compilerWidth A +
    (if j.val < d.pipeline.data then j.val else j.val + (NativeProgramCode.width d.pipeline.data d.pipeline.gates - d.pipeline.data))
  rw [if_neg (by omega)]
  omega

private theorem clean_after_data {n slots bits : ℕ} (x : Qubits (NativeProgramInterpreter.width n slots bits))
    (hz : ∀ j, n ≤ j.val → x j = false) : ¬NativeProgramInterpreter.dirty x := by
  rintro ((h | ⟨i, h⟩) | h)
  · have hZero : n ≤ (zeroWire n slots bits).val := by
      change n ≤ n + slots * bits + bits + 3
      omega
    exact Bool.false_ne_true ((hz _ hZero).symm.trans h)
  · have hCarry : n ≤ (carryWire n slots bits i).val := by
      change n ≤ n + slots * bits + 1 + i.val
      omega
    exact Bool.false_ne_true ((hz _ hCarry).symm.trans h)
  · have hSelect : n ≤ (selectionWire n slots bits).val := by
      change n ≤ n + slots * bits
      omega
    exact Bool.false_ne_true ((hz _ hSelect).symm.trans h)

/-- All classical compiler input bits and every Eval workspace have their
required initial values on the support of the prepared state. -/
theorem RoundBounds.initialState_ready (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (x : Qubits (d.width A)) (hx : d.initialState A packet x ≠ 0) :
    let y := x ∘ d.evalBank A
    let L := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    y ∘ W.localBank = Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet) ∧
      ¬gateDirty L y ∧ ¬readoutDirty L y ∧ ¬reportDirty L y ∧
      (∀ i, y (gateProgramWires L i) = false) ∧ (∀ i, y (readoutProgramWires L i) = false) := by
  classical
  let y := x ∘ d.evalBank A
  let L := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  have hEpr :
      (∀ i, x (d.quantumInput A i) = x (d.reference A i)) ∧
      (∀ j, (¬∃ i, d.quantumInput A i = j) → (¬∃ i, d.reference A i = j) → x j = d.loadedBasis A packet j) := by
    have hRun := d.run_beforeEval A packet hPacket x
    change d.initialState A packet x = _ at hRun
    by_contra h
    rw [hRun, if_neg h] at hx
    exact hx rfl
  have hTail (j : Fin (d.pipeline.width A)) (hj : d.pipeline.compilerWidth A + d.pipeline.data ≤ j.val) :
      y j = false := by
    change x (d.evalBank A j) = false
    rw [hEpr.2 _ (fun ⟨i, hi⟩ => ?_) (fun ⟨i, hi⟩ => d.reference_off_eval A i j hi)]
    · apply d.loadedBasis_outside A packet
      rintro ⟨i, hi⟩
      have he := congrArg Fin.val hi
      change (Padded.inputWire A d.pipeline.cap d.pipeline.time i).val = j.val at he
      have hI := (Padded.inputWire A d.pipeline.cap d.pipeline.time i).isLt
      change (Padded.inputWire A d.pipeline.cap d.pipeline.time i).val < d.pipeline.compilerWidth A at hI
      omega
    · have he := congrArg Fin.val hi
      change d.pipeline.compilerWidth A + i.val = j.val at he
      have hFit := d.inputFits
      have hIL := i.isLt
      omega
  have hGate (j : Fin (NativeProgramCode.width d.pipeline.data d.pipeline.gates)) (hj : d.pipeline.data ≤ j.val) :
      y (L.program j) = false := hTail _ (gate_after_data A d j hj)
  have hRead (j : Fin (NativeProgrammableReadout.width d.pipeline.data d.pipeline.reports))
      (hj : d.pipeline.data ≤ j.val) : y (L.readout j) = false := hTail _ (readout_after_data A d j hj)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← d.loadedBasis_eq_initial A packet]
    funext i
    change x (d.evalBank A (W.localBank i)) = d.loadedBasis A packet (d.evalBank A (W.localBank i))
    exact hEpr.2 _ (fun ⟨j, hj⟩ => compiler_outside_input A d i j hj)
      (fun ⟨j, hj⟩ => d.reference_off_eval A j _ hj)
  · change ¬NativeProgramInterpreter.dirty (y ∘ L.program)
    exact clean_after_data _ hGate
  · change ¬NativeProgramInterpreter.dirty (y ∘ L.readout)
    exact clean_after_data _ (fun j hj => hRead j (by omega))
  · rintro ⟨i, hi⟩
    have hz := hRead (NativeProgrammableReadout.report d.pipeline.data d.pipeline.reports i) (by
      change d.pipeline.data ≤ d.pipeline.data + i.val
      omega)
    exact Bool.false_ne_true (hz.symm.trans hi)
  · intro i
    apply hGate
    change d.pipeline.data ≤ d.pipeline.data +
      (finProdFinEquiv.symm i).1.val * NativeProgramCode.recordWidth d.pipeline.data +
      (finProdFinEquiv.symm i).2.val
    omega
  · intro i
    apply hRead
    change d.pipeline.data ≤ d.pipeline.data + d.pipeline.reports +
      (finProdFinEquiv.symm i).1.val * d.pipeline.data + (finProdFinEquiv.symm i).2.val
    omega

section Compiled

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- On each retained reference sector, the actual fixed first step loads the
program and executes the input Eval circuit. The reported block is its ordered
classical outcome followed by false padding. The equation also applies to the
empty fallback Eval program. -/
theorem firstStep_eval_amplitude (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) :
    let A := M.toTM2ComputableAux
    let L := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    let p := Padded.circuit A d.pipeline.cap d.pipeline.time
    let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet)
    let P := d.firstStep A
    let e := (Fin.castLEEmb hFit).trans (dataWire L)
    ∃ b, runLayered p (basisAmplitudes a) = basisAmplitudes b ∧
      (∀ x : Qubits (d.width A),
        let ψ := fun y => d.initialState A packet (Steane.replaceBits (d.evalBank A) x y)
        ∀ y, runLayered (W.preparation d.pipeline.fits p) ψ y ≠ 0 →
          ¬gateDirty L y ∧ ¬readoutDirty L y ∧ ¬reportDirty L y ∧
            hasGateCode L (evalWord E hFit) y ∧ hasReadout L (evalRoute d.pipeline.reports E hFit) y) ∧
      (∀ x : Qubits (d.width A),
        let y := x ∘ d.evalBank A
        let ψ := fun z => d.initialState A packet (Steane.replaceBits (d.evalBank A) x z)
        let loader := W.loader d.pipeline.fits
        let compiled (z : Qubits (d.pipeline.width A)) :=
          if (loader.before z) ∘ W.localBank = b then ψ (Steane.replaceBits W.localBank (loader.before z) a) else 0
        ¬gateDirty L y → ¬readoutDirty L y → hasGateCode L (evalWord E hFit) y →
        hasReadout L (evalRoute d.pipeline.reports E hFit) y →
        runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x =
          if y ∘ reportWire L = fun s => ((E.outW[s.val]?).map (y ∘ e)).getD false then
            runLayered E.circ (fun z => compiled (Steane.replaceBits e
              (Steane.replaceBits (reportWire L) y (fun _ => false)) z)) (y ∘ e)
          else 0) := by
  classical
  let A := M.toTM2ComputableAux
  let L := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet)
  obtain ⟨b, hb, hOut⟩ := Padded.circuit_padded_correct M (d.headerCode ++ packet)
    d.pipeline.time d.pipeline.cap hTime hCap
  let ψ (x : Qubits (d.width A)) (y : Qubits (d.pipeline.width A)) :=
    d.initialState A packet (Steane.replaceBits (d.evalBank A) x y)
  have hReady (x : Qubits (d.width A)) (y : Qubits (d.pipeline.width A)) (hy : ψ x y ≠ 0) :
      y ∘ W.localBank = a ∧ ¬gateDirty L y ∧ ¬readoutDirty L y ∧ ¬reportDirty L y ∧
        (∀ i, y (gateProgramWires L i) = false) ∧ (∀ i, y (readoutProgramWires L i) = false) := by
    have h := d.initialState_ready A packet hPacket (Steane.replaceBits (d.evalBank A) x y) hy
    have hReplace : Steane.replaceBits (d.evalBank A) x y ∘ d.evalBank A = y := by
      funext j
      exact Steane.replaceBits_inside _ _ _ _
    simpa only [hReplace] using h
  have hRawOut : b ∘ W.paddedOutput =
      paddedBank d.pipeline.cap (rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) := by
    change b ∘ Padded.outputWire A d.pipeline.cap d.pipeline.time = _
    exact hOut.trans (congrArg (paddedBank d.pipeline.cap) hRaw)
  refine ⟨b, hb, fun x y hy => ?_, fun x hxG hxR hxP hxW => ?_⟩
  · exact W.preparation_support d.pipeline.fits E hFit p a b hb hRawOut (ψ x) (hReady x) y hy
  · have hRun := d.firstStep_run A packet (zeroState (d.width A))
    have hInitial : runLayered (NativeEPR.circuit (d.eprWires A))
        (loadX (List.ofFn (d.headerWires A)) (padEnc d.headerCode)
          (loadX (List.ofFn (d.packetWires A)) (padEnc packet) (zeroState (d.width A)))) =
        d.initialState A packet := by
      have hAppend (a b : Layered (d.width A)) (v : QState (d.width A)) :
          runLayered (a ++ b) v = runLayered b (runLayered a v) := List.foldl_append ..
      simp only [RoundBounds.initialState, RoundBounds.prepare, hAppend, fixedReportCircuit_run]
    rw [hInitial] at hRun
    rw [hRun, Steane.runEmbedded_apply]
    exact W.run_eval d.pipeline.fits E hFit hG p a b hb (ψ x)
      (fun y hy => ⟨(hReady x y hy).1, (hReady x y hy).2.1, (hReady x y hy).2.2.1,
        (hReady x y hy).2.2.2.1⟩) (x ∘ d.evalBank A) hxG hxR hxP hxW

end Compiled

end

end QSampVerif.HonestSourceEval
