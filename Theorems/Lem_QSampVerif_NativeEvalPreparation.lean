import Theorems.Lem_QSampVerif_NativeEvalPaddedStep

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeProgramEncoding BoundedStackExecution Turing E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {m n gates reports localWidth cap : ℕ}

/-- Compute the classical program and copy it into the native Eval interpreter. -/
def CompilerWires.preparation {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap) (p : Layered localWidth) :
    Layered m :=
  Steane.embedCircuit W.localBank p ++ (W.loader hCap).circuit

theorem CompilerWires.preparation_run {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap) (p : Layered localWidth)
    (a b : Qubits localWidth) (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) (x : Qubits m) :
    let z := (W.loader hCap).before x
    runLayered (W.preparation hCap p) ψ x =
      if z ∘ W.localBank = b then ψ (Steane.replaceBits W.localBank z a) else 0 := by
  classical
  change runLayered (W.preparation hCap p) ψ x = _
  rw [CompilerWires.preparation, show ∀ a b : Layered m,
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) from fun _ _ => List.foldl_append ..]
  rw [Loader.run_before, Steane.runEmbedded_classicalFiber _ _ _ _ hp ψ hψ]

/-- Every nonzero amplitude after preparation has the exact immutable gate and
readout programs together with clean workspace and unmeasured report bits. -/
theorem CompilerWires.preparation_support {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (E : EvalCircuit) (hFit : E.N ≤ n) (p : Layered localWidth)
    (a b : Qubits localWidth) (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (hOut : b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports E hFit))
    (ψ : QState m)
    (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false))
    (x : Qubits m) (hx : runLayered (W.preparation hCap p) ψ x ≠ 0) :
    ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      hasGateCode L (evalWord E hFit) x ∧ hasReadout L (evalRoute reports E hFit) x := by
  classical
  let loader := W.loader hCap
  let z := loader.before x
  let y := Steane.replaceBits W.localBank z a
  have hInput (w : Qubits m) (hw : w ∘ W.localBank ≠ a) : ψ w = 0 := by
    by_contra he
    exact hw (hReady w he).1
  have hRun := W.preparation_run hCap p a b hp ψ hInput x
  change runLayered (W.preparation hCap p) ψ x = (if z ∘ W.localBank = b then ψ y else 0) at hRun
  rw [hRun] at hx
  have hFiber : z ∘ W.localBank = b := by
    by_contra h
    exact hx (if_neg h)
  rw [if_pos hFiber] at hx
  obtain ⟨_, hGate, hRead, hReport, hGCode, hRCode⟩ := hReady y hx
  obtain ⟨hg, hr, ho⟩ := reset_keeps_workspace W a z
  have hLoaded := loader.keeps_workspace z
  rw [show loader.loaded z = x from loader.loaded_before x] at hLoaded
  have hProgram (j : Fin (gates * NativeProgramCode.recordWidth n)) : z (gateProgramWires L j) = false := by
    rw [← hGCode j]
    symm
    exact Steane.replaceBits_outside _ _ _ _
      (fun ⟨i, hi⟩ => W.offGate i _ hi)
  have hAddress (j : Fin (reports * n)) : z (readoutProgramWires L j) = false := by
    rw [← hRCode j]
    symm
    exact Steane.replaceBits_outside _ _ _ _
      (fun ⟨i, hi⟩ => W.offReadout i _ hi)
  have hPayload : z ∘ W.paddedOutput.trans W.localBank = paddedBank cap (rawEvalProgram n gates reports E hFit) := by
    change (z ∘ W.localBank) ∘ W.paddedOutput = _
    rw [hFiber, hOut]
  have hInstall := Loader.installs_padded L _ hCap (fun i j => W.offGate (W.paddedOutput i) j)
    (fun i j => W.offReadout (W.paddedOutput i) j) E hFit z hPayload hProgram hAddress
  change hasGateCode L (evalWord E hFit) (loader.loaded z) ∧
    hasReadout L (evalRoute reports E hFit) (loader.loaded z) at hInstall
  rw [show loader.loaded z = x from loader.loaded_before x] at hInstall
  exact ⟨fun h => hGate (hg.mpr (hLoaded.1.mp h)), fun h => hRead (hr.mpr (hLoaded.2.1.mp h)),
    fun h => hReport (ho.mpr (hLoaded.2.2.mp h)), hInstall⟩

end

end QSampVerif.NativeEvalProgram
