import Theorems.Lem_QSampVerif_NativePacketPauliTwirl
import Theorems.Lem_QSampVerif_ProtocolTargetTerminalConsumedPads

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation
open scoped Matrix Classical

/-- Public physical wire order for a single terminal round's authenticated
packet. Flattening a Pauli, pad or original report uses the same chart. -/
def nativeTerminalPauliAddress (v packets : ℕ) :
    Fin packets × Positions v ≃ Fin (packets*(3*7^v)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The original measured word in the packet coordinates read by the
strict terminal decoder. -/
def nativeTerminalPauliReport (v packets : ℕ) :
    NativeMeasuredWord (packets*(3*7^v)) ≃ RegisterBasis v packets where
  toFun w := fun i p => w (nativeTerminalPauliAddress v packets (i,p))
  invFun a := fun x =>
    let y := (nativeTerminalPauliAddress v packets).symm x
    a y.1 y.2
  left_inv w := by
    funext j
    exact congrArg w ((nativeTerminalPauliAddress v packets).apply_symm_apply j)
  right_inv a := by
    funext i p
    change (fun z : Fin packets × Positions v => a z.1 z.2)
      ((nativeTerminalPauliAddress v packets).symm (nativeTerminalPauliAddress v packets (i,p))) = a i p
    rw [Equiv.symm_apply_apply]

/-- Decode the hidden, unpadded terminal word with the original strict
trap and Steane decoder. The public raw bytes are retained by the outer
native packet matrix. -/
noncomputable def nativeTerminalPauliAccept (v packets : ℕ) (π : Equiv.Perm (Positions v))
    (b : Qubits packets) : Finset (NativeMeasuredWord (packets*(3*7^v))) :=
  Finset.univ.filter fun y =>
    decodeRegisterZ v packets π (fun _ => ⟨0,0⟩) (nativeTerminalPauliReport v packets y) = some b

/-- Packetwise physical Pauli labels in the original measured-word chart. -/
def nativeTerminalPauliErrors (v packets : ℕ)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) : RegisterKeys v packets :=
  fun j => ⟨nativeTerminalPauliReport v packets q.1 j,nativeTerminalPauliReport v packets q.2 j⟩

/-- Put the actual authenticated input (with its consumed pad removed)
into the native packet twirl chart, with an arbitrary quantum reference. -/
noncomputable def nativeTerminalPauliInput {R : Type*} {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) :
    NativeMeasuredWord (packets*(3*7^v)) × R → ℂ :=
  fun x => encodeRegister v packets π (fun _ => ⟨0,0⟩) ψ (nativeTerminalPauliReport v packets x.1) x.2

private theorem terminalPauli_shift_trapZero {R : Type*} {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ)
    (b : Qubits packets) (j : Fin packets)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v)))
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked)
    (decoded : NativeMeasuredWord (packets*(3*7^v))) (hDecoded : decoded ∈ nativeTerminalPauliAccept v packets π b)
    (r : R) : nativeTerminalPauliInput π ψ (decoded+q.1,r) = 0 := by
  let e := nativeTerminalPauliErrors v packets q
  let k (_ : Fin packets) : Pad (Positions v) := ⟨0,0⟩
  let raw := nativeTerminalPauliReport v packets decoded
  have h := terminalAttackedDecodedDensity_trapZero π e k ψ raw b j hTrap
  have ha : decodeRegisterZ v packets π k raw = some b := (Finset.mem_filter.mp hDecoded).2
  simp only [terminalAttackedDecodedDensity,if_pos ha] at h
  let c := terminalAttackedRegister π e k ψ raw r
  have hZero : c * star c = 0 := congrArg (fun M : Matrix R R ℂ => M r r) h
  have hc : c = 0 := by
    rcases mul_eq_zero.mp hZero with h0 | h0
    · exact h0
    · exact star_eq_zero.mp h0
  dsimp only [c] at hc
  rw [terminalAttackedRegister_physical] at hc
  have hPhase : (∏ i, PauliBinary.sign ((e i).z ⬝ᵥ (raw i+(e i).x))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => PauliBinary.sign_ne_zero _)
  exact (mul_eq_zero.mp hc).resolve_left hPhase

/-- In the exact arbitrary native measured-Pauli expansion, a terminal
label that hits a checked trap has zero accepted vector for each hidden
decoded result, regardless of the outer ciphertext continuation. -/
theorem nativeTerminalPauliDiagonal_trapZero {R B : Type*} [Fintype R] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) (b : Qubits packets)
    (F : (NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) → Matrix B R ℂ)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v)))
    (j : Fin packets)
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked) :
    ∀ y ∈ nativeTerminalPauliAccept v packets π b,
      retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π ψ = 0 := by
  intro y hy
  rw [nativePacketDecodedPauliBranch_apply]
  have hZero : (fun r => nativeTerminalPauliInput π ψ (y+q.1,r)) = 0 :=
    funext (terminalPauli_shift_trapZero π ψ b j q hTrap y hy)
  rw [hZero,Matrix.mulVec_zero,smul_zero]

end QSampVerif.NativeFixedTranscript
