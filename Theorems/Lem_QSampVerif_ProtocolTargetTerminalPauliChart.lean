import Theorems.Lem_QSampVerif_NativeTerminalReadChart
import Theorems.Lem_QSampVerif_NativeTerminalPauliDiagonal
import Theorems.Lem_QSampVerif_ProtocolTargetNativePauliPath

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation CCZInjection NativeFixedTranscript RealCompilerLayout
open scoped Matrix Classical

noncomputable section

private abbrev TerminalWidth (v : ℕ) := 3*7^v

private abbrev TerminalStart (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length

private theorem targetTerminalReadDescriptor (lam : ℕ) (C : TargetCircuit) (i : Fin C.outW.length) :
    (targetReadRounds lam C)[TerminalStart lam C+i.val]? = some (.terminalZ i.val) := by
  exact targetReadRound_terminal lam C (Fin.cast (targetTerminalWires_length lam C).symm i)

private def terminalReadPacketEquiv (v : ℕ) (d : Option TargetReadRound)
    {i : ℕ} (e : d = some (.terminalZ i)) : NativeMeasuredWord (targetRoundPadWidth v d) ≃ Report v :=
  (Equiv.arrowCongr (finCongr (congrArg (targetRoundPadWidth v) e)) (Equiv.refl (ZMod 2))).trans
    (useReportWord v).symm

/-- The literal terminal row has precisely one authenticated packet at
its actual width in the native chronological read tape. -/
def targetTerminalReadPacketEquiv (v lam : ℕ) (C : TargetCircuit) (i : Fin C.outW.length) :
    NativeMeasuredWord (targetReadPadWidth v lam C (TerminalStart lam C+i.val)) ≃ Report v :=
  terminalReadPacketEquiv v _ (targetTerminalReadDescriptor lam C i)

theorem targetTerminalReadPacketEquiv_symm_dot (v lam : ℕ) (C : TargetCircuit)
    (i : Fin C.outW.length) (x y : Report v) :
    (targetTerminalReadPacketEquiv v lam C i).symm x ⬝ᵥ
      (targetTerminalReadPacketEquiv v lam C i).symm y = x ⬝ᵥ y := by
  have h (d : Option TargetReadRound) (e : d = some (.terminalZ i.val)) :
      (terminalReadPacketEquiv v d e).symm x ⬝ᵥ (terminalReadPacketEquiv v d e).symm y = x ⬝ᵥ y := by
    subst d
    exact Equiv.sum_comp finProdFinEquiv.symm (fun p => x p * y p)
  exact h _ (targetTerminalReadDescriptor lam C i)

theorem targetTerminalReadPacketEquiv_symm_table (v lam : ℕ) (C : TargetCircuit)
    (i : Fin C.outW.length) (x : Report v) :
    let e : TerminalWidth v = targetReadPadWidth v lam C (TerminalStart lam C+i.val) :=
      congrArg (targetRoundPadWidth v) (targetTerminalReadDescriptor lam C i).symm
    (targetTerminalReadPacketEquiv v lam C i).symm x =
      (Equiv.cast (congrArg NativeMeasuredWord e)) (useReportWord v x) := by
  have h (d : Option TargetReadRound) (e : d = some (.terminalZ i.val)) :
      (terminalReadPacketEquiv v d e).symm x =
        (Equiv.cast (congrArg NativeMeasuredWord (congrArg (targetRoundPadWidth v) e.symm))) (useReportWord v x) := by
    subst d
    rfl
  exact h _ (targetTerminalReadDescriptor lam C i)

private theorem targetTerminalReadPacketEquiv_add (v lam : ℕ) (C : TargetCircuit) (i : Fin C.outW.length)
    (x y : NativeMeasuredWord (targetReadPadWidth v lam C (TerminalStart lam C+i.val))) :
    targetTerminalReadPacketEquiv v lam C i (x+y) =
      targetTerminalReadPacketEquiv v lam C i x + targetTerminalReadPacketEquiv v lam C i y := rfl

private theorem terminalReadPacketEquiv_accept {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin C.outW.length) {d : Option TargetReadRound} (hD : d = some (.terminalZ i.val))
    (x : NativeMeasuredWord (targetRoundPadWidth v d)) :
    x ∈ targetRoundNativeAccept π b output d ↔
      MeasurementBasis.z.decode v π ⟨0,0⟩ (terminalReadPacketEquiv v d hD x) = some (output i) := by
  subst d
  change ((x : NativeMeasuredWord (TerminalWidth v)) ∈
      (if h : i.val < C.outW.length then strictUseMeasurementWords .z v π (output ⟨i.val,h⟩) else ∅)) ↔
    MeasurementBasis.z.decode v π ⟨0,0⟩ ((useReportWord v).symm x) = some (output i)
  simp only [dif_pos i.isLt,strictUseMeasurementWords,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The private strict fibre of the native terminal round is exactly
the zero-pad decoder on its literal physical packet coordinates. -/
theorem targetTerminalReadPacketEquiv_accept {v lam ambient : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin C.outW.length)
    (x : NativeMeasuredWord (targetReadPadWidth v lam C (TerminalStart lam C+i.val))) :
    x ∈ (targetNativePauliPath π cap b output step msg raw).accept (TerminalStart lam C+i.val) ↔
      MeasurementBasis.z.decode v π ⟨0,0⟩ (targetTerminalReadPacketEquiv v lam C i x) = some (output i) :=
  terminalReadPacketEquiv_accept π b output i (targetTerminalReadDescriptor lam C i) x

/-- Flatten just the private Pauli or strict clear packet table. The
original varying-width public reports are separate and stay on the path. -/
def targetTerminalReadWord (v lam : ℕ) (C : TargetCircuit) :
    (∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (TerminalStart lam C+i.val))) ≃
      NativeMeasuredWord (C.outW.length*TerminalWidth v) :=
  (Equiv.piCongrRight (targetTerminalReadPacketEquiv v lam C)).trans
    (nativeTerminalPauliReport v C.outW.length).symm

theorem targetTerminalReadWord_packet (v lam : ℕ) (C : TargetCircuit)
    (w : ∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (TerminalStart lam C+i.val))) :
    nativeTerminalPauliReport v C.outW.length (targetTerminalReadWord v lam C w) =
      fun i => targetTerminalReadPacketEquiv v lam C i (w i) :=
  by
    simp only [targetTerminalReadWord,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl

theorem targetTerminalReadWord_add (v lam : ℕ) (C : TargetCircuit)
    (x y : ∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (TerminalStart lam C+i.val))) :
    targetTerminalReadWord v lam C (x+y) = targetTerminalReadWord v lam C x + targetTerminalReadWord v lam C y := by
  apply (nativeTerminalPauliReport v C.outW.length).injective
  rw [show ∀ a b, nativeTerminalPauliReport v C.outW.length (a+b) =
    nativeTerminalPauliReport v C.outW.length a + nativeTerminalPauliReport v C.outW.length b from fun _ _ => rfl]
  simp only [targetTerminalReadWord_packet]
  funext i
  exact targetTerminalReadPacketEquiv_add v lam C i (x i) (y i)

theorem targetTerminalReadWord_mem {v lam ambient : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (w : ∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (TerminalStart lam C+i.val))) :
    targetTerminalReadWord v lam C w ∈ nativeTerminalPauliAccept v C.outW.length π output ↔
      ∀ i : Fin C.outW.length, w i ∈ (targetNativePauliPath π cap b output step msg raw).accept (TerminalStart lam C+i.val) := by
  simp only [nativeTerminalPauliAccept,Finset.mem_filter,Finset.mem_univ,true_and,
    targetTerminalReadWord_packet,decodeRegisterZ_eq_some]
  exact forall_congr' fun i => (targetTerminalReadPacketEquiv_accept π cap b output step msg raw i (w i)).symm

end

end QSampVerif
