import Theorems.Lem_QSampVerif_ProtocolNativeSourceOutput
import Theorems.Lem_QSampVerif_NativeWeightedSourceTapePaths

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval
open scoped Matrix BigOperators Classical

private theorem fairAverage_width_cast {a b : ℕ} (h : a = b) (f : Qubits a → ℝ) :
    rspFairAverage f = rspFairAverage (fun tape : Qubits b => f (tape ∘ Fin.cast h)) := by
  subst b
  rfl

/-- The actual accepted test has a fixed-source path expression with
exact original suffix randomness, setup tape, cipher choices and the two
raw replies per attempt. All source cipher weights are carried by the
physical first-response amplitudes. -/
theorem acceptedExpectation_protocolNativeSource_reindex {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (width W : ℕ)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hNext : ∀ tape (tr : Transcript), tr.length < front.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = front.next (front.view (commonInput lam C) tape tr))
    (hWidth : ∀ (seed : Qubits (V.coinLen (commonInput lam C))) (tr : Transcript),
      let x := commonInput lam C
      tr.length = V.rounds x → ∀ s : Str, V.output (V.view x (List.ofFn seed) tr) = some s → s.length = width) :
    let x := commonInput lam C
    let N := protocolPreparationPublicAttempts lam C
    let μ := protocolScale lam C.encode.length
    let κ := μ^b
    let L := protocolSourceDepth
    let bits := protocolCoinPrecision μ
    let sourceWidth := N*rspAttemptCoinWidth S κ L bits
    ∀ hTape : V.coinLen x = sourceWidth+W,
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let cipher := rspCoinTapeSections S κ L bits N
    let all := qubitsAppendEquiv sourceWidth W
    let tapeOf (base : Fin N → RSPAttemptSetupCoins bits) (crypto : Fin N → RSPAttemptCipherCoins S κ L)
        (extra : Qubits W) : Str :=
      List.ofFn (all.symm (cipher.symm (base,crypto),extra) ∘ Fin.cast hTape)
    acceptedExpectation D (fun s => outDist V P lam C (some s)) =
      (((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹) *
        ∑ extra : Qubits W, ∑ base : Fin N → RSPAttemptSetupCoins bits, ∑ crypto : Fin N → RSPAttemptCipherCoins S κ L,
          ∑ path : AttemptPath P 0 N,
            let tape := tapeOf base crypto extra
            let msg := protocolNativeSourceMessage S b suffix offset family lam C tape
            let data := weightedAttemptPathState P msg (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path (zeroState P.n)
            let tr := attemptPathTranscript P msg 0 N path
            let next := fun h => (V.next (V.view x tape h)).take (V.msgBound x)
            let output := fun h => nativeOutputWord width (V.output (V.view x tape h))
            let weight := fun o => D.accept (some (nativeOutputBits width o))
            (nativeAcceptedWeightedEffect P next output (2*N) (V.rounds x-2*N) tr weight *
              Matrix.vecMulVec data (star data)).trace.re := by
  intro x N μ κ L bits sourceWidth hTape setupWidth cipher all tapeOf
  let oldTape (tape : Qubits (V.coinLen x)) : Str := List.ofFn tape
  let newTape (tape : Qubits (sourceWidth+W)) : Str := oldTape (tape ∘ Fin.cast hTape)
  let message (tape : Str) := protocolNativeSourceMessage S b suffix offset family lam C tape
  let weight := fun o => D.accept (some (nativeOutputBits width o))
  let effect (tape : Str) (tr : Transcript) :=
    nativeAcceptedWeightedEffect P (fun h => (V.next (V.view x tape h)).take (V.msgBound x))
      (fun h => nativeOutputWord width (V.output (V.view x tape h))) (2*N) (V.rounds x-2*N) tr weight
  let G (tape : Qubits (V.coinLen x)) :=
    ∑ path : Path P 0 (2*N), let p := oldTape tape
      let ψ := pathState P (message p) 0 (2*N) path (zeroState P.n)
      (effect p (pathTranscript P (message p) 0 (2*N) path) * Matrix.vecMulVec ψ (star ψ)).trace.re
  have hActual := acceptedExpectation_protocolNativeSource hFront hCap D P lam C width hRounds hNext hWidth
  change acceptedExpectation D (fun s => outDist V P lam C (some s)) = rspFairAverage G at hActual
  rw [hActual,fairAverage_width_cast hTape]
  exact nativeWeightedSourceTapePaths S κ L bits N W P (message ∘ newTape) (effect ∘ newTape) (zeroState P.n)

end QSampVerif.HNTest.NativeMeasurement
