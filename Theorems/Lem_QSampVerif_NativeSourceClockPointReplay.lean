import Theorems.Lem_QSampVerif_NativeSourceWindowClockPositions
import Theorems.Lem_QSampVerif_NativeSourceLabelChronology

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Exact replay on every original pure history lifts to the full
retained or stationary source channel at its literal clock position. -/
theorem nativeSourceClockChannel_intertwine_onPure {n out : ℕ} (W : RSPKeepWindows) (i : Fin W.tagged.length)
    (hOut : out = nativeSourceAttemptRank W (i.val+1))
    (K : NativeSourceKetHistory n (nativeSourceAttemptRank W i.val) →ₗ[ℝ] NativeSourceKetHistory n out)
    (clock : ∀ j : Fin W.tagged.length, NativeSourceLabelState n (nativeSourceAttemptRank W j.val) →ₗ[ℝ]
      NativeSourceLabelState n (nativeSourceAttemptRank W (j.val+1)))
    (h : ∀ (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n (nativeSourceAttemptRank W i.val))),
      cast (congrArg (NativeSourceLabelState n) hOut)
        (nativeSourceLabelKetDensity n out (K (Finsupp.single (history,ψ) 1))) =
      clock i (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ)))) :
    ∀ x, nativeSourceLabelKetDensity n out (K x) =
      nativeSourceClockChannel (V := NativeSourceLabelState n) W clock i.val (nativeSourceAttemptRank W i.val) out
        (nativeSourceLabelKetDensity n (nativeSourceAttemptRank W i.val) x) := by
  subst out
  rw [nativeSourceClockChannel_at]
  exact nativeSourceLabelKetDensity_intertwine K (clock i) h

end QSampVerif.HNTest.NativeLabel
