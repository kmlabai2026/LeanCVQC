import Theorems.Lem_QSampVerif_NativeSourceWindowClockPositions
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The recorded local density channel is natural in its exact
output-width identification. -/
theorem NativeSourceLoggedCall.withOutputWidth_average {n m m' tape : ℕ} {A : Type*} [Fintype A]
    (T : A → NativeSourceLoggedCall n m tape) (w : A → ℝ) (h : m = m') :
    (∑ a, w a • ((T a).withOutputWidth h).labelStep) =
      cast (congrArg (fun t => (List (Qubits 9) →₀ Matrix (Qubits n) (Qubits n) ℂ) →ₗ[ℝ]
        (List (Qubits 9) →₀ Matrix (Qubits t) (Qubits t) ℂ)) h) (∑ a, w a • (T a).labelStep) := by
  subst m'
  rfl

/-- Reading one configured native stage back at the original
window ranks gives its own averaged local label density. -/
theorem nativeSourceClockChannel_callAverage {n tape : ℕ} {A : Type*} [Fintype A]
    (W : RSPKeepWindows) (i : Fin W.tagged.length) (out : ℕ)
    (hOut : out = nativeSourceAttemptRank W (i.val+1))
    (T : A → NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank W i.val)) (nativeSourceWidth n out) tape)
    (weight : A → ℝ)
    (C : ∀ j : Fin W.tagged.length,
      NativeSourceLabelState n (nativeSourceAttemptRank W j.val) →ₗ[ℝ]
        NativeSourceLabelState n (nativeSourceAttemptRank W (j.val+1)))
    (hCall : C i = ∑ a, weight a • ((T a).withOutputWidth (congrArg (nativeSourceWidth n) hOut)).labelStep) :
    nativeSourceClockChannel (V := NativeSourceLabelState n) W C i.val (nativeSourceAttemptRank W i.val) out =
      ∑ a, weight a • (T a).labelStep := by
  subst out
  rw [nativeSourceClockChannel_at,hCall]
  rfl

end QSampVerif.HNTest.NativeLabel
