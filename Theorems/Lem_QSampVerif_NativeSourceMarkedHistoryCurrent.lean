import Theorems.Lem_QSampVerif_NativeMarkedConditionalMass
import Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable
import Theorems.Lem_QSampVerif_HNNativeFailurePlacement

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeIndependentPrefixes NativeMeasurement
open scoped Matrix Classical

private theorem sourceEffectValue_embed_trace {k n : ℕ} (e : Fin k ↪ Fin n)
    (E : Matrix (Qubits k) (Qubits k) ℂ) (ψ : QState n) :
    sourceEffectValue (embedOp E e) ψ =
      (E * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [sourceEffectValue_embed]
  have h := congrArg Complex.re (referenceMarginal_quad_trace e E ψ)
  rw [Complex.re_sum] at h
  exact (Finset.sum_congr rfl fun _ _ => sourceEffectValue_quadratic _ _).trans h

/-- A current effect observes the full incoming chronological ensemble
through its actual ordered prover core. The earlier private records select
the effect without renormalizing any of their carried amplitudes. -/
theorem nativeSourceHistoryObservable_ketSum {n k : ℕ}
    (E : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (x : NativeSourceKetHistory n k) :
    nativeSourceHistoryObservable n k E (nativeSourceKetDensity n k x) =
      x.sum fun p w => w * sourceEffectValue (embedOp (E p.1) (nativeSourceLiveCore n k)) p.2 := by
  simp only [nativeSourceKetDensity,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [sourceEffectValue_embed_trace,nativeSourceHistoryObservable,Finsupp.lsum_single]
  rfl

private theorem nativeMarkedPlacedTestWinMass_eq_effect {k n : ℕ} (e : Fin k ↪ Fin n) (S : QFHEScheme)
    (κ L bits : ℕ) (first second : RoundStep k) (decode : RSPFirstDecoder) (v : QState n) :
    ((2 : ℝ)^bits)⁻¹ * ∑ coin : Qubits bits,
        nativeMarkedTestWinMass S κ L (placeSourceRound e first) (placeSourceRound e second) decode
          (sourceTrial (sampleSourceCoins bits coin)) v =
      sourceEffectValue (embedOp (sampledSourceWinEffect S κ L bits first second decode) e) v := by
  rw [← sampledSourceWinEffect_place, sampledSourceWinEffect_value]
  have hFit (coin : Qubits bits) : (sourceTrial (sampleSourceCoins bits coin)).first.jointSize ≤ 3 :=
    (cliffordTrial_withinFrame (sampleSourceCoins bits coin)).1
  simp only [sampledCliffordScore,nativeMarkedTestWinMass_eq_score _ _ _ _ _ _ _ (hFit _)]

/-- Conditional on any carried native history block, fresh test coins
compute the exact next test-win mass on the original two prover rounds. -/
theorem nativeSourceMarkedHistory_testWin (P : Prover) (S : QFHEScheme) (κ L bits k i : ℕ)
    (decode : RSPFirstDecoder) (x : NativeSourceKetHistory P.n k) :
    let first := markedOriginalStep P (2*i)
    let second := markedOriginalStep P (2*i+1)
    (x.sum fun p w => w * (((2 : ℝ)^bits)⁻¹ * ∑ coin : Qubits bits,
        nativeMarkedTestWinMass S κ L (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true)
          decode (sourceTrial (sampleSourceCoins bits coin)) p.2)) =
      nativeSourceHistoryObservable P.n k (fun _ => sampledSourceWinEffect S κ L bits first second decode)
        (nativeSourceKetDensity P.n k x) := by
  intro first second
  rw [nativeSourceHistoryObservable_ketSum]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun y => x p * y) (nativeMarkedPlacedTestWinMass_eq_effect (nativeSourceLiveCore P.n k) S κ L
    bits first second decode p.2)

private theorem nativeMarkedPlacedBadMass_eq_effect {k n : ℕ} (e : Fin k ↪ Fin n) (S : QFHEScheme)
    (κ L : ℕ) (first second : RoundStep k) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (selected : SourceRecord S κ L (placeSourceRound e first) → MarkedContinuationSetting)
    (message : SourceRecord S κ L (placeSourceRound e first) → Str) (v : QState n) :
    nativeMarkedBadMass S κ L (placeSourceRound e first) (placeSourceRound e second) anchor axes decode selected message v =
      sourceEffectValue (embedOp (physicalSourceBadEffect S κ L first second decode anchor axes) e) v := by
  rw [nativeMarkedBadMass_eq_effect,physicalSourceBadEffect_value,physicalSourceFailure_place,
    sourceEffectValue_embed]
  simp only [physicalSourceBadEffect_value]

/-- The observable bad outcome of an active marked call is exact for
arbitrary prior source history and arbitrary recorded continuation ports.
All raw first and second replies remain in the measured bad mass. -/
theorem nativeSourceMarkedHistory_badMass (P : Prover) (S : QFHEScheme) (κ L k i : ℕ)
    (decode : RSPFirstDecoder) (anchor : List NativeSourcePublicRecord → Fin 9)
    (axes : List NativeSourcePublicRecord → SourceAxisRequest)
    (selected : List NativeSourcePublicRecord → SourceRecord S κ L (nativeOriginalSourceStep P k i false) → MarkedContinuationSetting)
    (message : List NativeSourcePublicRecord → SourceRecord S κ L (nativeOriginalSourceStep P k i false) → Str)
    (x : NativeSourceKetHistory P.n k) :
    let first := markedOriginalStep P (2*i)
    let second := markedOriginalStep P (2*i+1)
    (x.sum fun p w => w * nativeMarkedBadMass S κ L (nativeOriginalSourceStep P k i false)
        (nativeOriginalSourceStep P k i true) (anchor p.1) (axes p.1) decode (selected p.1) (message p.1) p.2) =
      nativeSourceHistoryObservable P.n k (fun h => physicalSourceBadEffect S κ L first second decode (anchor h) (axes h))
        (nativeSourceKetDensity P.n k x) := by
  intro first second
  rw [nativeSourceHistoryObservable_ketSum]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun y => x p * y) (nativeMarkedPlacedBadMass_eq_effect (nativeSourceLiveCore P.n k) S κ L
    first second (anchor p.1) (axes p.1) decode (selected p.1) (message p.1) p.2)

end QSampVerif.HNTest.NativeLabel
