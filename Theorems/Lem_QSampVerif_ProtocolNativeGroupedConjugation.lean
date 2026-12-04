import Theorems.Lem_QSampVerif_ProtocolNativeGroupedReadout
import Theorems.Lem_QSampVerif_NativeProverConjugatedEffect

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel
open scoped Matrix Classical

noncomputable section

/-- The original accepted-output test has the same real weight on
both the original and conjugated native verifier-prover continuations. -/
theorem nativeAcceptedWeightedEffect_conjugated {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) :
    nativeAcceptedWeightedEffect P.conjugated next output start rounds history weight =
      (nativeAcceptedWeightedEffect P next output start rounds history weight).map star := by
  simp only [nativeAcceptedWeightedEffect,nativeMatrix_mapStar_sum,adaptiveEffect_conjugated]
  apply Finset.sum_congr rfl
  intro o _
  ext x y
  let z := adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history x y
  change (weight o : ℂ) * (starRingEnd ℂ) z = (starRingEnd ℂ) ((weight o : ℂ)*z)
  rw [map_mul]
  have hReal : (starRingEnd ℂ) (weight o : ℂ) = (weight o : ℂ) := Complex.conj_ofReal _
  rw [hReal]

/-- The source cut's actual grouped effect conjugates on the same
original transcript and private verifier tape. Both cases of the
original realizability guard are kept. -/
theorem protocolGroupedSourceEffect_conjugated {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str) (P : Prover)
    (decode : Str → Option O) (weight : O → ℝ) (later : Str) (log : RSPAttemptLog) :
    protocolGroupedSourceEffect S p V x P.conjugated decode weight later log =
      (protocolGroupedSourceEffect S p V x P decode weight later log).map star := by
  by_cases h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w
  · simp only [protocolGroupedSourceEffect,dif_pos h,nativeAcceptedWeightedEffect_conjugated]
  · simp only [protocolGroupedSourceEffect,dif_neg h]
    ext i j
    simp only [Matrix.map_apply,Matrix.zero_apply,star_zero]

/-- A conjugated-majority source term can be evaluated against the same
original test by applying the conjugated strategy to its conjugated
incoming signed physical source density. -/
theorem protocolGroupedSourceEffect_conjugated_payoff {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str) (P : Prover)
    (decode : Str → Option O) (weight : O → ℝ) (later : Str) (log : RSPAttemptLog)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (protocolGroupedSourceEffect S p V x P.conjugated decode weight later log * ρ.map star).trace.re =
      (protocolGroupedSourceEffect S p V x P decode weight later log * ρ).trace.re := by
  rw [protocolGroupedSourceEffect_conjugated]
  exact nativeMatrix_mapStar_payoff _ _

end

end QSampVerif.HNTest.NativeMeasurement
