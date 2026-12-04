import Theorems.Lem_QSampVerif_NativeSourceTapeRetainedWord
import Theorems.Lem_QSampVerif_NativeTapeProgramTargets

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- A continuation on the old chart can use the protected tape and
leave the two appended phase guard wires for the final readout. -/
theorem nativeSourcePhaseGuard_embed_commute {m : ℕ} (W : Layered m) (χ : QState (m+2)) :
    markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
      (runLayered (Steane.embedCircuit (coreWire m 2) W) χ) =
    runLayered (Steane.embedCircuit (coreWire m 2) W)
      (markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits χ) := by
  apply runLayered_historyFiber
  intro l hl g hg j hj x b
  obtain ⟨core,rfl⟩ := NativeTapeTemplate.embedded_target_mem (coreWire m 2) W hl hg hj
  funext i
  apply Function.update_of_ne
  intro he
  have hv := congrArg Fin.val he
  change m+i.val = core.val at hv
  omega

/-- The reconstructed label and the original reserved second reply
can be recorded before checking the phase guards. On the successful
guard fiber this is the exact raw branch with its original weight. -/
theorem nativeSourcePhaseGuard_reconstructedSecond {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (answer : Fin 9 ↪ Fin tape) (dst : Fin (reentryResponseStep B anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (ψ : QState (regularTagWidth n)) (χ : QState (regularTagWidth n+tape+2)) (c : ℂ)
    (hAnswer : ∀ j, a (answer j) = false) (hDst : ∀ j, a (dst j) = false)
    (hApart : ∀ j, dst j ∉ Set.range answer) :
    let m := regularTagWidth n+tape
    let W := (nativeSourceTapeReentryLayout n tape answer).moveLabel ++
      nativeSourceFixedReply (reentryResponseStep B anchor []) [] dst
    (∀ x : Qubits (m+2), (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape ≠ a → χ x = 0) →
    (∀ x : Qubits (m+2), (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape = a →
      x (packetWire m 2 0) = false → x (packetWire m 2 1) = true →
      c * χ x = ψ ((x ∘ coreWire m 2) ∘ coreWire (regularTagWidth n) tape)) →
    c • markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
      (runLayered (Steane.embedCircuit (coreWire m 2) W) χ) =
      ∑ v : Qubits 9, ∑ raw : Qubits B.outW.length,
        let φ := nativeMarkedSecondLinear B anchor [] raw (retainedRecordedKet v ψ ∘ retainedLayoutBasis n)
        let b := Steane.replaceBits dst (Steane.replaceBits answer a v) (reentryResponseReport B anchor [] raw)
        withPacket (n := m) (packet := 2) (withPacket φ b) nativeSourceAcceptedPhaseBits := by
  intro m W hSupport hAmplitude
  rw [nativeSourcePhaseGuard_embed_commute,← Steane.runLayered_smul,
    nativeSourcePhaseGuard_project a ψ χ c hSupport hAmplitude,withPacket_embed]
  rw [show runLayered W (withPacket ψ a) = _ from
    nativeSourceTapeReconstructedSecond_run B anchor [] answer dst a hAnswer hDst hApart ψ]
  funext x
  simp only [withPacket,Finset.sum_apply]
  split <;> simp_all

/-- The old-label phase keeps the decoder's protected label and
takes the original second response on the already recorded live chart. -/
theorem nativeSourcePhaseGuard_savedSecond {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (dst : Fin (reentryResponseStep B anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (ψ : QState (regularTagWidth n)) (χ : QState (regularTagWidth n+tape+2)) (c : ℂ)
    (hDst : ∀ j, a (dst j) = false) :
    let m := regularTagWidth n+tape
    let W := nativeSourceFixedReply (reentryResponseStep B anchor []) [] dst
    (∀ x : Qubits (m+2), (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape ≠ a → χ x = 0) →
    (∀ x : Qubits (m+2), (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape = a →
      x (packetWire m 2 0) = false → x (packetWire m 2 1) = true →
      c * χ x = ψ ((x ∘ coreWire m 2) ∘ coreWire (regularTagWidth n) tape)) →
    c • markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
      (runLayered (Steane.embedCircuit (coreWire m 2) W) χ) =
      ∑ raw : Qubits B.outW.length,
        let φ := nativeMarkedSecondLinear B anchor [] raw ψ
        let b := Steane.replaceBits dst a (reentryResponseReport B anchor [] raw)
        withPacket (n := m) (packet := 2) (withPacket φ b) nativeSourceAcceptedPhaseBits := by
  intro m W hSupport hAmplitude
  rw [nativeSourcePhaseGuard_embed_commute,← Steane.runLayered_smul,
    nativeSourcePhaseGuard_project a ψ χ c hSupport hAmplitude,withPacket_embed]
  rw [show runLayered W (withPacket ψ a) = _ from
    nativeSourceTapeReenteredSecond_run B anchor [] dst a hDst ψ]
  funext x
  simp only [withPacket,Finset.sum_apply]
  split <;> simp_all

end QSampVerif.HNTest.NativeLabel
