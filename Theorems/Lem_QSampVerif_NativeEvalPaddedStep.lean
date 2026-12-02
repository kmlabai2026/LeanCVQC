import Theorems.Lem_QSampVerif_NativeEvalPaddedLoading
import Theorems.Lem_QSampVerif_NativeClassicalFiber
import Theorems.Lem_QSampVerif_BoundedStackPaddedCircuit

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeProgramEncoding BoundedStackExecution
open NativeProgramInterpreter (recordWire zeroWire carryWire selectionWire)
open Turing E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin

noncomputable section

variable {m n gates reports cap localWidth : ℕ}

private theorem record_bounds (data slots bits : ℕ) (s : Fin slots) (j : Fin bits) :
    data ≤ (recordWire data slots bits s j).val ∧
      (recordWire data slots bits s j).val < data + slots * bits := by
  have hs := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt s.isLt)
  rw [Nat.succ_mul] at hs
  have hj := j.isLt
  change data ≤ data + s.val * bits + j.val ∧ data + s.val * bits + j.val < data + slots * bits
  omega

private theorem loader_keeps_gate (L : Loader m n gates reports) (x : Qubits m)
    (q : Fin (NativeProgramCode.width n gates))
    (hq : n + gates * NativeProgramCode.recordWidth n ≤ q.val) :
    L.loaded x (L.eval.program q) = x (L.eval.program q) := by
  apply L.outside
  · rintro ⟨a, h⟩
    let bits := NativeProgramCode.recordWidth n
    let u : Fin gates × Fin bits := finProdFinEquiv.symm a
    change L.eval.program (recordWire n gates bits u.1 u.2) = L.eval.program q at h
    have he := congrArg Fin.val (L.eval.program.injective h)
    have hu := (record_bounds n gates bits u.1 u.2).2
    exact (Nat.not_lt_of_ge hq) (he ▸ hu)
  · rintro ⟨a, h⟩
    let u : Fin reports × Fin n := finProdFinEquiv.symm a
    change L.eval.readout (recordWire (n + reports) reports n u.1 u.2) = L.eval.program q at h
    obtain ⟨j, hj, _⟩ := L.eval.disjointBanks _ _ h.symm
    have he := congrArg Fin.val hj
    change q.val = j.val at he
    have hjlt := j.isLt
    omega

private theorem loader_keeps_readout (L : Loader m n gates reports) (x : Qubits m)
    (q : Fin (NativeProgrammableReadout.width n reports)) (hq : n ≤ q.val)
    (hBound : q.val < n + reports ∨ n + reports + reports * n ≤ q.val) :
    L.loaded x (L.eval.readout q) = x (L.eval.readout q) := by
  apply L.outside
  · rintro ⟨a, h⟩
    let d : Fin gates × Fin (NativeProgramCode.recordWidth n) := finProdFinEquiv.symm a
    change L.eval.program (recordWire n gates _ d.1 d.2) = L.eval.readout q at h
    obtain ⟨j, _, hj⟩ := L.eval.disjointBanks _ _ h
    have he := congrArg Fin.val hj
    change q.val = j.val at he
    have hjlt := j.isLt
    omega
  · rintro ⟨a, h⟩
    let u : Fin reports × Fin n := finProdFinEquiv.symm a
    change L.eval.readout (recordWire (n + reports) reports n u.1 u.2) = L.eval.readout q at h
    have he := congrArg Fin.val (L.eval.readout.injective h)
    have hu := record_bounds (n + reports) reports n u.1 u.2
    omega

private theorem zero_after_records (data slots bits : ℕ) :
    data + slots * bits ≤ (zeroWire data slots bits).val := by
  change data + slots * bits ≤ data + slots * bits + bits + 3
  omega

private theorem carry_after_records (data slots bits : ℕ) (j : Fin (bits + 2)) :
    data + slots * bits ≤ (carryWire data slots bits j).val := by
  change data + slots * bits ≤ data + slots * bits + 1 + j.val
  omega

/-- The output transfer changes only program records and preserves clean
selection scratch and the initialized report register. -/
theorem Loader.keeps_workspace (L : Loader m n gates reports) (x : Qubits m) :
    (gateDirty L.eval (L.loaded x) ↔ gateDirty L.eval x) ∧
    (readoutDirty L.eval (L.loaded x) ↔ readoutDirty L.eval x) ∧
    (reportDirty L.eval (L.loaded x) ↔ reportDirty L.eval x) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gateDirty, NativeProgramInterpreter.dirty, Function.comp_apply]
    rw [loader_keeps_gate L x (zeroWire ..) (zero_after_records ..),
      loader_keeps_gate L x (selectionWire ..) (by rfl)]
    have hCarry (j : Fin (NativeProgramCode.recordWidth n + 2)) :
        L.loaded x (L.eval.program (carryWire n gates (NativeProgramCode.recordWidth n) j)) =
          x (L.eval.program (carryWire n gates (NativeProgramCode.recordWidth n) j)) :=
      loader_keeps_gate L x _ (carry_after_records ..)
    simp only [hCarry]
  · simp only [readoutDirty, NativeProgramInterpreter.dirty, Function.comp_apply]
    have hk (q : Fin (NativeProgrammableReadout.width n reports)) (hq : n + reports + reports * n ≤ q.val) :
        L.loaded x (L.eval.readout q) = x (L.eval.readout q) :=
      loader_keeps_readout L x q (by omega) (.inr hq)
    rw [hk (zeroWire ..) (zero_after_records ..), hk (selectionWire ..) (by rfl)]
    have hCarry (j : Fin (n + 2)) :
        L.loaded x (L.eval.readout (carryWire (n + reports) reports n j)) =
          x (L.eval.readout (carryWire (n + reports) reports n j)) :=
      hk _ (carry_after_records ..)
    simp only [hCarry]
  · have hReport (i : Fin reports) : L.loaded x (reportWire L.eval i) = x (reportWire L.eval i) := by
      have hi := i.isLt
      apply loader_keeps_readout
      · change n ≤ n + i.val
        omega
      · left
        change n + i.val < n + reports
        omega
    simp only [reportDirty, hReport]

/-- Placement of a padded classical circuit disjoint from both quantum
interpreter banks. Its ordered output is measured in the native encoding. -/
structure CompilerWires (L : Layout m n gates reports) (localWidth cap : ℕ) where
  localBank : Fin localWidth ↪ Fin m
  paddedOutput : Fin (2 * cap) ↪ Fin localWidth
  offGate : ∀ i j, localBank i ≠ L.program j
  offReadout : ∀ i j, localBank i ≠ L.readout j

def CompilerWires.loader {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (fits : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap) : Loader m n gates reports :=
  Loader.fromPadded L (W.paddedOutput.trans W.localBank) fits (fun i j => W.offGate (W.paddedOutput i) j)
    (fun i j => W.offReadout (W.paddedOutput i) j)

def CompilerWires.circuit {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (fits : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) : Layered m :=
  Steane.embedCircuit W.localBank p ++ (W.loader fits).circuit ++ NativeEvalProgram.circuit L

private theorem reset_keeps_workspace {L : Layout m n gates reports}
    (W : CompilerWires L localWidth cap) (a : Qubits localWidth) (x : Qubits m) :
    let y := Steane.replaceBits W.localBank x a
    (gateDirty L y ↔ gateDirty L x) ∧ (readoutDirty L y ↔ readoutDirty L x) ∧
      (reportDirty L y ↔ reportDirty L x) := by
  dsimp only
  have hg : Steane.replaceBits W.localBank x a ∘ L.program = x ∘ L.program := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => W.offGate i j hi)
  have hr : Steane.replaceBits W.localBank x a ∘ L.readout = x ∘ L.readout := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => W.offReadout i j hi)
  have he (s : Fin reports) :
      Steane.replaceBits W.localBank x a (reportWire L s) = x (reportWire L s) :=
    congrFun hr (NativeProgrammableReadout.report n reports s)
  simp only [gateDirty, readoutDirty, reportDirty, hg, hr, he, iff_self, and_self]

/-- The compiled classical basis computation, program transfer and native Eval
interpreter run as one fixed circuit. On the installed-program fiber the
reported amplitudes are those of the original Eval circuit. -/
theorem CompilerWires.run_eval {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (E : EvalCircuit) (hFit : E.N ≤ n) (hGates : E.circ.flatten.length ≤ gates)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m)
    (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x)
    (x : Qubits m) (hxG : ¬gateDirty L x) (hxR : ¬readoutDirty L x)
    (hgCode : hasGateCode L (evalWord E hFit) x) (hrCode : hasReadout L (evalRoute reports E hFit) x) :
    let e := (Fin.castLEEmb hFit).trans (dataWire L)
    let loader := W.loader hCap
    let compiled (z : Qubits m) := if (loader.before z) ∘ W.localBank = b
      then ψ (Steane.replaceBits W.localBank (loader.before z) a) else 0
    runLayered (W.circuit hCap p) ψ x =
      if x ∘ reportWire L = fun s => ((E.outW[s.val]?).map (x ∘ e)).getD false then
        runLayered E.circ (fun y => compiled (Steane.replaceBits e
          (Steane.replaceBits (reportWire L) x (fun _ => false)) y)) (x ∘ e)
      else 0 := by
  classical
  let loader := W.loader hCap
  let ξ := runLayered (Steane.embedCircuit W.localBank p) ψ
  let ζ := runLayered loader.circuit ξ
  have hInput (z : Qubits m) (hz : z ∘ W.localBank ≠ a) : ψ z = 0 := by
    by_contra h
    exact hz (hReady z h).1
  have hξ := Steane.runEmbedded_classicalFiber W.localBank p a b hp ψ hInput
  have hζ (z : Qubits m) : ζ z = if (loader.before z) ∘ W.localBank = b
      then ψ (Steane.replaceBits W.localBank (loader.before z) a) else 0 := by
    change runLayered loader.circuit (runLayered (Steane.embedCircuit W.localBank p) ψ) z = _
    rw [Loader.run_before, hξ]
  have hClean (z : Qubits m) (hz : ζ z ≠ 0) :
      ¬gateDirty L z ∧ ¬readoutDirty L z ∧ ¬reportDirty L z := by
    rw [hζ] at hz
    split at hz
    next _ =>
      obtain ⟨_, hg, hr, ho⟩ := hReady _ hz
      obtain ⟨hg₁, hr₁, ho₁⟩ := reset_keeps_workspace W a (loader.before z)
      have hBack := loader.keeps_workspace (loader.before z)
      rw [loader.loaded_before] at hBack
      obtain ⟨hg₂, hr₂, ho₂⟩ := hBack
      exact ⟨fun h => hg (hg₁.mpr (hg₂.mp h)), fun h => hr (hr₁.mpr (hr₂.mp h)),
        fun h => ho (ho₁.mpr (ho₂.mp h))⟩
    next _ => exact (hz rfl).elim
  have hg (z : Qubits m) (hz : gateDirty L z) : ζ z = 0 := by
    by_contra h
    exact (hClean z h).1 hz
  have hr (z : Qubits m) (hz : readoutDirty L z) : ζ z = 0 := by
    by_contra h
    exact (hClean z h).2.1 hz
  have ho (z : Qubits m) (hz : reportDirty L z) : ζ z = 0 := by
    by_contra h
    exact (hClean z h).2.2 hz
  have hCircuit : runLayered (W.circuit hCap p) ψ = runLayered (NativeEvalProgram.circuit L) ζ := by
    simp only [CompilerWires.circuit, runLayered, List.foldl_append]
    rfl
  rw [hCircuit, NativeEvalProgram.run_eval L E hFit hGates ζ hg hr ho x hxG hxR hgCode hrCode]
  simp only [hζ]
  rfl

/-- A padded execution computing the exact raw Eval program supplies a
compiler basis output which installs both runtime program banks. -/
theorem CompilerWires.padded_installs {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : Layout m n gates reports) (E : EvalCircuit) (hFit : E.N ≤ n)
    (cap t : ℕ) (w : Str) (hTime : M.time.eval w.length ≤ t) (hBound : w.length + t * pushMax M.tm.m ≤ cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (W : CompilerWires L (Padded.width M.toTM2ComputableAux cap t) cap)
    (hW : W.paddedOutput = Padded.outputWire M.toTM2ComputableAux cap t)
    (hRaw : f w = rawEvalProgram n gates reports E hFit) :
    ∃ b, runLayered (Padded.circuit M.toTM2ComputableAux cap t)
        (basisAmplitudes (Padded.initialBasis M.toTM2ComputableAux cap t w)) = basisAmplitudes b ∧
      ∀ x : Qubits m, x ∘ W.localBank = b →
        (∀ i, x (gateProgramWires L i) = false) →
        (∀ i, x (readoutProgramWires L i) = false) →
        hasGateCode L (evalWord E hFit) ((W.loader hCap).loaded x) ∧
          hasReadout L (evalRoute reports E hFit) ((W.loader hCap).loaded x) := by
  obtain ⟨b, hb, hOut⟩ := Padded.circuit_padded_correct M w t cap hTime hBound
  refine ⟨b, hb, fun x hx hg hr => ?_⟩
  have hOutput : x ∘ W.paddedOutput.trans W.localBank = paddedBank cap (rawEvalProgram n gates reports E hFit) := by
    change (x ∘ W.localBank) ∘ W.paddedOutput = _
    rw [hx, hW, hOut, hRaw]
  exact Loader.installs_padded L _ hCap (fun i j => W.offGate (W.paddedOutput i) j)
    (fun i j => W.offReadout (W.paddedOutput i) j) E hFit x hOutput hg hr

end

end QSampVerif.NativeEvalProgram
