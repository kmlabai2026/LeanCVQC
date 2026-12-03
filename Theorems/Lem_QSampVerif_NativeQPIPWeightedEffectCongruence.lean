import Theorems.Lem_QSampVerif_NativeQPIPWeightedEffect
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixCongruence

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 320000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- The actual accepted weighted output test factors through any
classical quotient that preserves all future messages and terminal
output symbols. The effect equality holds before any input is chosen. -/
theorem nativeAcceptedWeightedEffect_eq_of_suffix {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next₀ next₁ : Transcript → Str) (out₀ out₁ : Transcript → Option O)
    (start rounds : ℕ) (left right : Transcript) (weight : O → ℝ)
    (hNext : ∀ tail : Transcript, tail.length < rounds → next₀ (left ++ tail) = next₁ (right ++ tail))
    (hOut : ∀ tail : Transcript, tail.length = rounds → out₀ (left ++ tail) = out₁ (right ++ tail)) :
    nativeAcceptedWeightedEffect P next₀ out₀ start rounds left weight =
      nativeAcceptedWeightedEffect P next₁ out₁ start rounds right weight := by
  unfold nativeAcceptedWeightedEffect
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  apply adaptiveEffect_congr_prefix P _ _ _ _ _ _ _ _ hNext
  intro tail hLen
  rw [hOut tail hLen]

/-- A rejected source prefix has zero accepted effect when every
completion of its remaining chronological rounds rejects. -/
theorem nativeAcceptedWeightedEffect_zero_of_suffix {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (out : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ)
    (hOut : ∀ tail : Transcript, tail.length = rounds → out (history ++ tail) = none) :
    nativeAcceptedWeightedEffect P next out start rounds history weight = 0 := by
  unfold nativeAcceptedWeightedEffect
  apply Finset.sum_eq_zero
  intro o _
  have hReject (tail : Transcript) (hLen : tail.length = rounds) :
      decide (out (history ++ tail) = some o) = false := by rw [hOut tail hLen]; rfl
  rw [adaptiveEffect_zero_of_terminal_rejection _ _ _ _ _ _ hReject,smul_zero]

end QSampVerif.NativeFixedTranscript
