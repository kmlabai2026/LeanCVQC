import Theorems.Lem_QSampVerif_NativeSourceTapeRecordPlacement
import Theorems.Lem_QSampVerif_NativeSourceFixedAttemptCircuit

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- Run the first original response at its unchanged live coordinates,
copy all raw outcomes to the protected row, then execute the common
phase circuit on the enlarged chart with freshly allocated guards. -/
def nativeSourceTapeFirstPhase {n tape : ℕ} (first : RoundStep n)
    (message : Str) (raw : Fin first.outW.length ↪ Fin tape)
    (phase : Layered (regularTagWidth n+tape+2)) : Layered (regularTagWidth n+tape+2) :=
  Steane.embedCircuit (coreWire (regularTagWidth n+tape) 2)
    (Steane.embedCircuit (sourceTapeChartPlacement (regularTagInputWire n) tape)
      (nativeSourceFixedReply first message raw)) ++ phase

/-- There is one chronological phase circuit for all original raw first
replies. Its coherent state equals the sum of the physically recorded
source branches with both phase guard cells initially blank. -/
theorem nativeSourceTapeFirstPhase_run {n tape : ℕ} (first : RoundStep n)
    (message : Str) (dst : Fin first.outW.length ↪ Fin tape)
    (phase : Layered (regularTagWidth n+tape+2)) (a : Qubits tape) (ψ : QState n)
    (hBlank : ∀ j, a (dst j) = false) :
    let m := regularTagWidth n+tape
    let initial := withPacket (Steane.onRegister (regularTagInputWire n) ψ) a
    runLayered (nativeSourceTapeFirstPhase first message dst phase)
      (withPacket (n := m) (packet := 2) initial (fun _ => false)) =
      ∑ raw : Qubits first.outW.length,
        let data := Steane.onRegister (regularTagInputWire n) (response (some first) message ψ raw)
        let record := Steane.replaceBits dst a raw
        runLayered phase (withPacket (n := m) (packet := 2) (withPacket data record) (fun _ => false)) := by
  intro m initial
  let W := nativeSourceFixedReply first message dst
  let e := sourceTapeChartPlacement (regularTagInputWire n) tape
  let V := Steane.embedCircuit (coreWire m 2) (Steane.embedCircuit e W)
  let φ (raw : Qubits first.outW.length) : QState (n+tape) :=
    withPacket (response (some first) message ψ raw) (Steane.replaceBits dst a raw)
  let out (σ : QState (n+tape)) :=
    withPacket (n := m) (packet := 2) (Steane.onRegister e σ) (fun _ => false)
  have hIn : withPacket (n := m) (packet := 2) initial (fun _ => false) = out (withPacket ψ a) := by
    unfold initial out
    rw [sourceTapeChartPlacement_withPacket]
  have hOut (raw : Qubits first.outW.length) :
      out (φ raw) = withPacket (n := m) (packet := 2)
        (withPacket (Steane.onRegister (regularTagInputWire n) (response (some first) message ψ raw))
          (Steane.replaceBits dst a raw)) (fun _ => false) := by
    unfold out φ
    rw [sourceTapeChartPlacement_withPacket]
  have hRun (σ : QState (n+tape)) : runLayered V (out σ) = out (runLayered W σ) := by
    unfold V out
    rw [withPacket_embed,Steane.run_onRegister]
  have hSum : out (∑ raw, φ raw) = ∑ raw, out (φ raw) := by
    funext x
    simp only [out,withPacket,Steane.onRegister,Finset.sum_apply]
    split
    · split <;> simp
    · simp
  change runLayered (V++phase) (withPacket (n := m) (packet := 2) initial (fun _ => false)) = _
  rw [hIn,show runLayered (V++phase) (out (withPacket ψ a)) =
      runLayered phase (runLayered V (out (withPacket ψ a))) from List.foldl_append ..,hRun]
  rw [show runLayered W (withPacket ψ a) = ∑ raw, φ raw from nativeSourceFixedReply_run first message dst a hBlank ψ,hSum]
  rw [← nativeCircuitLinear_apply,map_sum]
  simp only [nativeCircuitLinear_apply,hOut]

end QSampVerif.HNTest.NativeLabel
