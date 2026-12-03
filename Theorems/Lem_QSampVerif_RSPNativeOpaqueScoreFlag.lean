import Theorems.Lem_QSampVerif_RSPSourceOpaqueCounter
import Theorems.Lem_QSampVerif_RSPNativeCounterTemplate
import Theorems.Lem_QSampVerif_NativeAdaptiveTerminalProgram

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open NativeTapeTemplate BoundedStackExecution E261Clock Turing
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A single fixed polynomial-time program evaluates the actual source
score from the original raw report wires and a tape whose retained
challenge keys have been replaced by independent coins. -/
theorem rspOpaqueCounterTemplate_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width size : ℕ} (source : Fin size ↪ Fin width) (rows : List (List (Fin width)))
        (C₀ d κ L bits N : ℕ) (modes : List RSPComputationMode) (code input : Str) (a : Qubits width)
        (V : ClassicalVerifier) (tape : Str) (dummy : ℕ → RSPAttemptCoins S κ L bits),
        rows.length = 2*N → 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        List.ofFn (a ∘ source) = rspOpaquePreparationTape S κ L bits C₀ modes.length d N tape dummy →
        let clip := V.msgBound input
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape
          (rows.map (fun row => (row.map a).take clip))
        f (instantiate a (rspCounterTemplate source rows clip C₀ d κ L bits N modes code input)) =
          unary (rspAttemptChecks C₀ d modes.length log).toNat := by
  obtain ⟨f,hPPT,hCounter⟩ := rspOpaquePreparationCounter_polytime hS
  refine ⟨f,hPPT,?_⟩
  intro width size source rows C₀ d κ L bits N modes code input a V tape dummy hRows hC hd hK hTape clip log
  let tr : Transcript := rows.map (fun row => ([],row.map a))
  have hLen : tr.length/2 = N := by simp only [tr,List.length_map,hRows]; omega
  have hf := hCounter V input tr C₀ d κ L bits modes tape code dummy hC hd hK
  dsimp only at hf
  rw [hLen] at hf
  rw [rspCounterTemplate_instantiate source rows clip C₀ d κ L bits N modes code input a V rfl,hTape]
  change f (rspVerifierCounterInput C₀ d κ L bits N modes (rspOpaquePreparationTape S κ L bits C₀ modes.length d N tape dummy)
    code (V.view input (rspOpaquePreparationTape S κ L bits C₀ modes.length d N tape dummy) tr)) = _
  rw [hf]
  have hRaw : tr.map (fun row => row.2.take (V.msgBound input)) = rows.map (fun row => (row.map a).take clip) := by
    simp only [tr,List.map_map,Function.comp_def,clip]
  rw [hRaw]

/-- On each basis branch the compiled source score uses only its declared
read-only inputs, leaves the original records unchanged, and sets one
physical flag exactly to the accepted attempt guard. -/
theorem rspOpaqueScoreFlag_basis {n w : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (cap t : ℕ) (L : ProgramLayout n w (Padded.width M.toTM2ComputableAux cap t))
    (input : Template w) (a : Qubits n) (pass : Bool)
    (hCapPos : 0 < cap) (hTime : M.time.eval input.length ≤ t)
    (hCap : input.length+t*pushMax M.tm.m ≤ cap) (hInit : ∀ i, a (L.work i) = false)
    (hRead : f (instantiate (a ∘ L.source) input) = unary pass.toNat) :
    ∃ b : Qubits n, runLayered (programCircuit M cap t L input) (basisAmplitudes a) = basisAmplitudes b ∧
      b (AdaptiveTapeSchedule.terminalAnswer M cap t L hCapPos) = pass ∧
      ∀ i, i ∉ Set.range L.work → b i = a i := by
  obtain ⟨z,hRun,hOutput⟩ := programCircuit_basis M cap t L input a hInit hTime hCap
  refine ⟨Steane.replaceBits L.work a z,hRun,?_,fun i hi => Steane.replaceBits_outside L.work a z i hi⟩
  let index : Fin (2*cap) := ⟨1,by omega⟩
  let cell := Padded.outputWire M.toTM2ComputableAux cap t index
  have hOut := congrFun hOutput index
  change z cell = paddedBank cap (f (instantiate (a ∘ L.source) input)) index at hOut
  change Steane.replaceBits L.work a z (L.work cell) = pass
  rw [Steane.replaceBits_inside,hOut,hRead]
  cases pass <;> rfl

end QSampVerif.HNTest.NativeMeasurement
