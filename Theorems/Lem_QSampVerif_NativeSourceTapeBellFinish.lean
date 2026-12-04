import Theorems.Lem_QSampVerif_NativeSourceLoggedBellGuard
import Theorems.Lem_QSampVerif_NativeSourceFixedAttemptCircuit

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeTapeTemplate Turing
open NativePacket BoundedStackExecution E261Clock NativeFixedTranscript
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The original Bell response is followed by its original clipped
Bell test and source score test. Each raw Bell reply stays present for
the accepted suffix and no earlier readout is lost. -/
theorem nativeSourceTapeBellFinish_run {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (C₀ d K side N bound : ℕ) [NeZero side] (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Fin 9 → Fin width) (s : RoundStep n) (msg : Str)
    (dst : Fin s.outW.length ↪ Fin tape) (rawTemplate : Template width) (a : Qubits tape)
    (hPositive : 0 < cap) (hRaw : ∀ j, a (dst j) = false) (hWork : ∀ j, a (L.work j) = false)
    (hDst : ∀ j, dst j ∉ Set.range L.work) (hFresh : ∀ j, L.work j ∉ Set.range dst)
    (hLabel : ∀ i j, L.source (label i j) ∉ Set.range dst) :
    let w := nativeSourceLoggedBellGuardTemplate C₀ d K side N request label rawTemplate
    let log := nativeSourceProtectedLog K N request (fun i j => a (L.source (label i j)))
    let accepted (raw : Qubits s.outW.length) := rspAttemptChecks C₀ d K log && rspTagReplyAccepted side log ((List.ofFn raw).take bound)
    let before (raw : Qubits s.outW.length) := Steane.replaceBits dst a raw
    let C := nativeSourceFixedReply s msg dst ++ Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap →
    (∀ raw, instantiate (before raw ∘ L.source) rawTemplate = (List.ofFn raw).take bound) →
    (∀ v : Qubits width,
      f (instantiate v w) = unary (rspAttemptChecks C₀ d K (nativeSourceProtectedLog K N request (fun i j => v (label i j))) &&
        rspTagReplyAccepted side (nativeSourceProtectedLog K N request (fun i j => v (label i j))) (instantiate v rawTemplate)).toNat) →
    ∃ record : Qubits s.outW.length → Qubits tape,
      (∀ raw, record raw ∘ dst = raw ∧ record raw (AdaptiveTapeSchedule.terminalAnswer M cap t L hPositive) = accepted raw) ∧
      (∀ raw j, j ∉ Set.range L.work → j ∉ Set.range dst → record raw j = a j) ∧
      ∀ ψ : QState n, runLayered C (withPacket ψ a) =
        ∑ raw : Qubits s.outW.length, withPacket (response (some s) msg ψ raw) (record raw) := by
  intro w log accepted before C hTime hCap hTemplate hFormat
  have hStage (raw : Qubits s.outW.length) :
      ∃ b, b (AdaptiveTapeSchedule.terminalAnswer M cap t L hPositive) = accepted raw ∧
        (∀ j, j ∉ Set.range L.work → b j = before raw j) ∧
        ∀ ψ : QState n, runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w))
          (withPacket ψ (before raw)) = withPacket ψ b := by
    have hBlank (j : Fin (Padded.width M.toTM2ComputableAux cap t)) : before raw (L.work j) = false :=
      (Steane.replaceBits_outside dst a raw _ (hFresh j)).trans (hWork j)
    have hLabels : (fun i j => before raw (L.source (label i j))) = fun i j => a (L.source (label i j)) := by
      funext i j
      exact Steane.replaceBits_outside dst a raw _ (hLabel i j)
    have hResult := nativeSourceLoggedBellGuard_run (n := n) M L C₀ d K side N request label rawTemplate
      (before raw) hPositive hBlank hTime hCap (hFormat (before raw ∘ L.source))
    simpa only [hLabels,hTemplate,log,accepted] using hResult
  let record (raw : Qubits s.outW.length) := (hStage raw).choose
  refine ⟨record,?_,?_,?_⟩
  · intro raw
    refine ⟨?_,(hStage raw).choose_spec.1⟩
    funext j
    exact ((hStage raw).choose_spec.2.1 (dst j) (hDst j)).trans (Steane.replaceBits_inside dst a raw j)
  · intro raw j hOff hRawOff
    exact ((hStage raw).choose_spec.2.1 j hOff).trans (Steane.replaceBits_outside dst a raw j hRawOff)
  · intro ψ
    let A := nativeSourceFixedReply s msg dst
    let F := Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)
    change runLayered (A++F) (withPacket ψ a) = _
    rw [show runLayered (A++F) (withPacket ψ a) = runLayered F (runLayered A (withPacket ψ a)) from List.foldl_append ..,
      nativeSourceFixedReply_run s msg dst a hRaw ψ,← nativeCircuitLinear_apply,map_sum]
    simp only [nativeCircuitLinear_apply]
    exact Finset.sum_congr rfl (fun raw _ => (hStage raw).choose_spec.2.2 _)

end QSampVerif.HNTest.NativeLabel
