import Theorems.Lem_QSampVerif_NativeSourceTapeReentry
import Theorems.Lem_QSampVerif_NativeSourceTapeRecordPlacement

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

/-- After the selected first response, apply its actual native marked
extraction and chosen physical word on the live chart. The recorded
answer then leaves the chart before its reserved second reply. -/
def nativeSourceTapeRetainedWord {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (word : Layered (regularTagWidth n)) (answer : Fin 9 ↪ Fin tape)
    (dst : Fin (reentryResponseStep B anchor []).outW.length ↪ Fin tape) :
    Layered (regularTagWidth n+tape) :=
  Steane.embedCircuit (coreWire (regularTagWidth n) tape) (nativeMarkedExtraction B anchor ++ word) ++
    ((nativeSourceTapeReentryLayout n tape answer).moveLabel ++
      nativeSourceFixedReply (reentryResponseStep B anchor []) [] dst)

/-- The original extracted register and every protected earlier record
give all the exact unnormalized selected-word kets after the true
second response. The same continuation applies to both ciphertexts. -/
theorem nativeSourceTapeRetainedWord_run {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (word : Layered (regularTagWidth n)) (answer : Fin 9 ↪ Fin tape)
    (dst : Fin (reentryResponseStep B anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (hAnswer : ∀ j, a (answer j) = false) (hDst : ∀ j, a (dst j) = false)
    (hApart : ∀ j, dst j ∉ Set.range answer) (ψ : QState n) :
    let φ := runLayered word (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ))
    runLayered (nativeSourceTapeRetainedWord B anchor word answer dst)
      (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) =
      ∑ v : Qubits 9, ∑ raw : Qubits B.outW.length,
        withPacket (nativeMarkedSecondLinear B anchor [] raw (retainedRecordedKet v φ ∘ retainedLayoutBasis n))
          (Steane.replaceBits dst (Steane.replaceBits answer a v) (reentryResponseReport B anchor [] raw)) := by
  intro φ
  let c := nativeMarkedExtraction B anchor ++ word
  let d := (nativeSourceTapeReentryLayout n tape answer).moveLabel ++
    nativeSourceFixedReply (reentryResponseStep B anchor []) [] dst
  let p := coreWire (regularTagWidth n) tape
  have hExtraction : runLayered c (Steane.onRegister (regularTagInputWire n) ψ) = φ := by
    unfold c
    rw [show ∀ W V : Layered (regularTagWidth n), ∀ u : QState (regularTagWidth n),
      runLayered (W++V) u = runLayered V (runLayered W u) from fun _ _ _ => List.foldl_append ..,
      nativeMarkedExtraction_apply]
  change runLayered (Steane.embedCircuit p c ++ d) (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) = _
  rw [show ∀ U W : Layered (regularTagWidth n+tape), ∀ σ : QState (regularTagWidth n+tape),
      runLayered (U++W) σ = runLayered W (runLayered U σ) from fun _ _ _ => List.foldl_append ..,
    withPacket_embed,hExtraction]
  exact nativeSourceTapeReconstructedSecond_run B anchor [] answer dst a hAnswer hDst hApart φ

/-- Read the actual two phase guard wires in their native order. -/
def nativeSourceAcceptedPhaseBits : Qubits 2 := fun i => decide (i.val = 1)

theorem nativeSourceAcceptedPhaseBits_iff {m : ℕ} (x : Qubits (m+2)) :
    x ∘ packetWire m 2 = nativeSourceAcceptedPhaseBits ↔
      x (packetWire m 2 0) = false ∧ x (packetWire m 2 1) = true := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨hControl,hOutcome⟩
    funext i
    fin_cases i
    · exact hControl
    · exact hOutcome

/-- The exact phase amplitudes on the successful raw history form one
retained ket with its original two stored guard bits. This equality
includes the cryptographic branch amplitude and vanishes on every
other recorded history. -/
theorem nativeSourcePhaseGuard_project {n tape : ℕ} (a : Qubits tape) (ψ : QState n)
    (χ : QState (n+tape+2)) (c : ℂ)
    (hSupport : ∀ x : Qubits (n+tape+2),
      (x ∘ coreWire (n+tape) 2) ∘ packetWire n tape ≠ a → χ x = 0)
    (hAmplitude : ∀ x : Qubits (n+tape+2),
      (x ∘ coreWire (n+tape) 2) ∘ packetWire n tape = a →
        x (packetWire (n+tape) 2 0) = false → x (packetWire (n+tape) 2 1) = true →
        c * χ x = ψ ((x ∘ coreWire (n+tape) 2) ∘ coreWire n tape)) :
    c • markedHistoryFiber (fun x => x ∘ packetWire (n+tape) 2) nativeSourceAcceptedPhaseBits χ =
      withPacket (n := n+tape) (packet := 2) (withPacket ψ a) nativeSourceAcceptedPhaseBits := by
  funext x
  by_cases hg : x ∘ packetWire (n+tape) 2 = nativeSourceAcceptedPhaseBits
  · obtain ⟨hControl,hOutcome⟩ := (nativeSourceAcceptedPhaseBits_iff x).mp hg
    by_cases ha : (x ∘ coreWire (n+tape) 2) ∘ packetWire n tape = a
    · simpa only [markedHistoryFiber,Pi.smul_apply,smul_eq_mul,withPacket,if_pos hg,if_pos ha] using
        hAmplitude x ha hControl hOutcome
    · simp only [markedHistoryFiber,Pi.smul_apply,smul_eq_mul,withPacket,if_pos hg,if_neg ha,hSupport x ha,mul_zero]
  · simp only [markedHistoryFiber,Pi.smul_apply,smul_eq_mul,withPacket,if_neg hg,mul_zero]

end QSampVerif.HNTest.NativeLabel
