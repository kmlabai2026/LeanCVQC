import Theorems.Lem_QSampVerif_MBQCRecordedCopy

set_option autoImplicit false

namespace QSampVerif.MBQCRecordedCopy

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

/-- A complete fixed-slot real-copy branch separates the ordered Pauli
output from the measured and scratch coordinates. The discarded factor
retains the actual branch amplitude and its dependence on the raw records. -/
theorem fixedSlot_outputFactor {n width : ℕ} (gates : List (Option (Instr n)))
    (L : MBQCQuantumGrid (n+2) (fixedGateSlotCopyPlan gates none).shape.columns width)
    (B : MBQCCopyReplay) (hRows : B.rows = n+2)
    (hChoice : B.choice = .real (fun r c => (fixedGateSlotCopyPlan gates none).angles.getD (c*(n+2)+r) 0))
    (ket : Fin width → Bool → ℂ) (u : QState (n+2)) (hNorm : bornWeight u = 1)
    (hReady : MBQCRealTrajectory.Ready L B ⟨0,by simp [fixedGateSlotCopyPlan]⟩ ket) :
    let cols := (fixedGateSlotCopyPlan gates none).shape.columns
    let last : Fin cols := ⟨cols-1,by simp [cols,fixedGateSlotCopyPlan]⟩
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,by simp [fixedGateSlotCopyPlan]⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let keys (r : Fin (n+2)) := B.outputKey cols r.val
    let measured := (edgeRecords L B).foldl replayRecord start
    let done := (terminalRecords L B last).foldl replayRecord measured
    let output := MBQCNativeTerminal.address L last
    let result := terminalPauli keys *ᵥ runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
    bornWeight result = 1 ∧ ∃ discard : QState width,
      (∀ x, done x = result (x ∘ output) * discard x) ∧
      (∀ x y : Qubits width, (∀ q, q ∉ Set.range output → x q = y q) → discard x = discard y) := by
  let p := fixedGateSlotCopyPlan gates none
  let cols := p.shape.columns
  let angle := fun r c => p.angles.getD (c*(n+2)+r) 0
  let hr : 2 ≤ n+2 := by omega
  let hc : 0 < cols := by simp [cols,p,fixedGateSlotCopyPlan]
  let c : Fin cols := ⟨cols-1,by omega⟩
  let keys (r : Fin (n+2)) := B.outputKey cols r.val
  let e := MBQCNativeTerminal.address L c
  let residual := MBQCRealTrajectory.finalKets L B ket
  let finalKets := (List.finRange (n+2)).foldl (MBQCNativeTerminal.updateKets L c keys) residual
  let expected := runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
  let result := terminalPauli keys *ᵥ expected
  obtain ⟨a,_,hRun,hReadyFinal⟩ := MBQCRealTrajectory.run_edges L hr B hRows angle hChoice hc ket u hReady
  obtain ⟨b,_,hNative⟩ := MBQCRealTrajectory.fixedSlot_output gates u
  obtain ⟨z,_,hTerminal⟩ := terminalPhase_transport keys
  have hNormOut : bornWeight result = 1 :=
    (MBQCNativeTerminal.terminalPauli_bornWeight _ _).trans ((runLayered_preserves_born_weight _ _).trans hNorm)
  refine ⟨hNormOut, fun x => ((a * b) * z) * ∏ q ∈ MBQCRegister.outside e, finalKets q (x q),?_,?_⟩
  · intro x
    rw [terminalRecords_run,edgeRecords_run,hRun]
    rw [MBQCNativeTerminal.run_state L c keys residual _ (fun r j => hReadyFinal.2 r c j le_rfl)]
    change MBQCRegister.state e (terminalPhase keys *ᵥ (a • (realCopyRowPad keys *ᵥ _))) finalKets x = _
    simp only [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, hTerminal, Matrix.smul_mulVec]
    rw [show MBQCRealTrajectory.logicalOutput hr angle cols u = b • expected from hNative,
      Matrix.mulVec_smul, smul_smul]
    change ((a*z)*b) * result (x ∘ e) * (∏ q ∈ MBQCRegister.outside e, finalKets q (x q)) = _
    ring
  · intro x y hXY
    apply congrArg (((a * b) * z) * ·)
    apply Finset.prod_congr rfl
    intro q hq
    rw [hXY q ((MBQCRegister.mem_outside e q).mp hq)]

end

end QSampVerif.MBQCRecordedCopy
