import Theorems.Lem_QSampVerif_RSPTagProgram
import Theorems.Lem_QSampVerif_RSPHonestTagCompleteness
import Theorems.Lem_QSampVerif_NativeEvalPreparation
import Theorems.Lem_QSampVerif_NativeEvalProgramSupport
import Theorems.Lem_QSampVerif_HonestSourceEvalFiber

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeProgramEncoding
open BoundedStackExecution Turing E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {m n gates reports cap localWidth : ℕ} (r : ℕ) [NeZero r]

/-- Each data-register fiber contains the exact chronological source product
on the retained banks and arbitrary amplitudes on unused data. -/
def ChronologicalTagFiber (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (data : Fin n ↪ Fin m) (ψ : QState m) : Prop :=
  ∀ z : Qubits m, ∃ unused : QState n,
    (∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x) ∧
    (fun y => ψ (Steane.replaceBits data z y)) = chronologicalBankInput r log hKeep hb hn bank unused

/-- The classical input is fixed and both programmable banks start clear. -/
def TagInterpreterReady {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (a : Qubits localWidth) (ψ : QState m) : Prop :=
  ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
    ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
    (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false)

/-- Once the exact Bell program is computed and loaded, every nonzero final
amplitude gives an accepted report from the fixed physical readout wires. -/
theorem rspTagCompiled_accepted {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hReady : TagInterpreterReady W a ψ)
    (hFiber : ChronologicalTagFiber r log hKeep hb hn bank (dataWire L) ψ)
    (x : Qubits m) (hx : runLayered (W.circuit hCap p) ψ x ≠ 0) :
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    let E := rspTagEval r n ports
    E.circ.flatten.length ≤ gates → E.outW.length = reports →
    b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports E (by exact le_rfl)) →
    rspTagReplyAccepted r log (List.ofFn (x ∘ reportWire L)) = true := by
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let E := rspTagEval r n ports
  dsimp only
  intro hG hR hOut
  change E.circ.flatten.length ≤ gates at hG
  change E.outW.length = reports at hR
  have hFit : E.N ≤ n := le_rfl
  change b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports E hFit) at hOut
  let ζ := runLayered (W.preparation hCap p) ψ
  have hCircuit : runLayered (W.circuit hCap p) ψ = runLayered (NativeEvalProgram.circuit L) ζ := by
    simp only [CompilerWires.circuit, CompilerWires.preparation, ζ, runLayered, List.foldl_append]
  have hInstalled (z : Qubits m) (hz : ζ z ≠ 0) :
      installed L (evalWord E hFit) (evalRoute reports E hFit) z := by
    obtain ⟨hg, hr, _, hgCode, hrCode⟩ := W.preparation_support hCap E hFit p a b hp hOut ψ hReady z hz
    exact ⟨hg, hr, hgCode, hrCode⟩
  obtain ⟨hxG, hxR, hgCode, hrCode⟩ := circuit_installed ζ hInstalled x (hCircuit ▸ hx)
  have hAmplitude := W.run_eval hCap E hFit hG p a b hp ψ
    (fun z hz => ⟨(hReady z hz).1, (hReady z hz).2.1, (hReady z hz).2.2.1, (hReady z hz).2.2.2.1⟩)
    x hxG hxR hgCode hrCode
  let e : Fin n ↪ Fin m := (Fin.castLEEmb hFit).trans (dataWire L)
  have he : e = dataWire L := by ext i; rfl
  let loader := W.loader hCap
  let cleared := Steane.replaceBits (reportWire L) x (fun _ => false)
  let z := loader.before cleared
  let base := Steane.replaceBits W.localBank z a
  let compiled (v : Qubits m) :=
    if (loader.before v) ∘ W.localBank = b then ψ (Steane.replaceBits W.localBank (loader.before v) a) else 0
  let readout (s : Fin reports) := ((E.outW[s.val]?).map (x ∘ e)).getD false
  change runLayered (W.circuit hCap p) ψ x =
    (if x ∘ reportWire L = readout then
      runLayered E.circ (fun y => compiled (Steane.replaceBits e cleared y)) (x ∘ e) else 0) at hAmplitude
  rw [hAmplitude] at hx
  have hReadout : x ∘ reportWire L = readout := by
    by_contra hBad
    exact hx (if_neg hBad)
  rw [if_pos hReadout] at hx
  have hOff (i : Fin localWidth) (j : Fin n) : W.localBank i ≠ e j := W.offGate i _
  have hCompiled (y : Qubits n) : compiled (Steane.replaceBits e cleared y) =
      (if z ∘ W.localBank = b then ψ (Steane.replaceBits e base y) else 0) := by
    unfold compiled
    rw [show loader.before (Steane.replaceBits e cleared y) = Steane.replaceBits e z y from
      HonestSourceEval.Loader.before_data loader hFit cleared y]
    have hLocal : Steane.replaceBits e z y ∘ W.localBank = z ∘ W.localBank := by
      funext i
      exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => hOff i j hj.symm)
    rw [hLocal, HonestSourceEval.replaceComm W.localBank e hOff]
  have hFiberIn : (fun y : Qubits E.N => compiled (Steane.replaceBits e cleared y)) =
      fun y => if z ∘ W.localBank = b then ψ (Steane.replaceBits e base y) else 0 :=
    funext hCompiled
  rw [hFiberIn] at hx
  have hCompiler : z ∘ W.localBank = b := by
    by_contra hBad
    simp only [if_neg hBad] at hx
    exact hx (congrFun (Steane.runLayered_zero E.circ) (x ∘ e))
  simp only [if_pos hCompiler, he] at hx
  obtain ⟨unused, hUnused, hInput⟩ := hFiber base
  rw [hInput] at hx
  have hPass := chronologicalTagReport_accepted r log hKeep hb hn bank unused hUnused (x ∘ dataWire L) hx
  have hRead := HonestSourceEval.take_report E reports hR.le (x ∘ e)
  rw [List.take_of_length_le (by simpa only [List.length_ofFn] using hR.symm.le)] at hRead
  change List.ofFn readout = E.outW.map (x ∘ e) at hRead
  rw [hReadout, hRead, he]
  exact hPass

end

end QSampVerif.HNTest.NativeMeasurement
