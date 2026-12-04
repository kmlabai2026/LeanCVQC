import Theorems.Lem_QSampVerif_NativeSourceClockStagePlacement
import Theorems.Lem_QSampVerif_NativeSourceOriginalAdviceSchedule

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

namespace NativeSourceClockStageFamily

/-- Record a common gate limit for local stages with different original
compiler bounds. The executed call and its tape retain their types. -/
def withGateBound {n bound common : ℕ} {W : RSPKeepWindows} {i : Fin W.tagged.length} {A : Type*}
    (stage : NativeSourceClockStageFamily n W i A bound) (hBound : bound ≤ common) :
    NativeSourceClockStageFamily n W i A common :=
  ⟨stage.width,stage.run,stage.input_chart,fun a => (stage.gates_le a).trans hBound,stage.tests_le⟩

theorem withGateBound_width {n bound common : ℕ} {W : RSPKeepWindows} {i : Fin W.tagged.length} {A : Type*}
    (stage : NativeSourceClockStageFamily n W i A bound) (hBound : bound ≤ common) :
    (stage.withGateBound hBound).width = stage.width := rfl

/-- Present a compiled local stage with its exact advice type after
identifying the original attempt's mode on the clock. -/
def withAdvice {n bound : ℕ} {W : RSPKeepWindows} {i : Fin W.tagged.length}
    {A B : Type*} (stage : NativeSourceClockStageFamily n W i B bound) (e : A → B) :
    NativeSourceClockStageFamily n W i A bound :=
  ⟨stage.width,fun a => stage.run (e a),fun a => stage.input_chart (e a),fun a => stage.gates_le (e a),
    fun a => stage.tests_le (e a)⟩

/-- Every literal position receives the same original stationary or
retained compiler selected by the verifier's keep schedule. -/
noncomputable def byOriginalKeep {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (mode : Fin W.before.length → SourcePhysicalPhaseMode) (i : Fin W.tagged.length) (bound : ℕ)
    (stationary : (W.tagged.get i).2 = false →
      NativeSourceClockStageFamily n W i (RSPAttemptCipherCoins S κ L) bound)
    (growing : ∀ h : (W.tagged.get i).2 = true,
      NativeSourceClockStageFamily n W i
        (NativeSourceRetainedAdvice S κ L (mode ⟨nativeSourceAttemptRank W i.val,nativeSourceAttemptRank_lt_of_kept W i h⟩)) bound) :
    NativeSourceClockStageFamily n W i (NativeSourceAttemptAdvice S κ L (nativeSourceAttemptMode W mode i)) bound :=
  if h : (W.tagged.get i).2 = true then
    (growing h).withAdvice (cast (congrArg (NativeSourceAttemptAdvice S κ L) (nativeSourceAttemptMode_retained W mode i h)))
  else
    let hFalse : (W.tagged.get i).2 = false := Bool.eq_false_of_not_eq_true h
    (stationary hFalse).withAdvice (cast (congrArg (NativeSourceAttemptAdvice S κ L) (nativeSourceAttemptMode_stationary W mode i hFalse)))

theorem byOriginalKeep_stationary {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (mode : Fin W.before.length → SourcePhysicalPhaseMode) (i : Fin W.tagged.length) (bound : ℕ)
    (stationary : (W.tagged.get i).2 = false →
      NativeSourceClockStageFamily n W i (RSPAttemptCipherCoins S κ L) bound)
    (growing : ∀ h : (W.tagged.get i).2 = true,
      NativeSourceClockStageFamily n W i
        (NativeSourceRetainedAdvice S κ L (mode ⟨nativeSourceAttemptRank W i.val,nativeSourceAttemptRank_lt_of_kept W i h⟩)) bound)
    (h : (W.tagged.get i).2 = false) :
    byOriginalKeep S κ L W mode i bound stationary growing =
      (stationary h).withAdvice (cast (congrArg (NativeSourceAttemptAdvice S κ L) (nativeSourceAttemptMode_stationary W mode i h))) := by
  unfold byOriginalKeep
  rw [dif_neg (by rw [h]; decide)]

theorem byOriginalKeep_growing {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (mode : Fin W.before.length → SourcePhysicalPhaseMode) (i : Fin W.tagged.length) (bound : ℕ)
    (stationary : (W.tagged.get i).2 = false →
      NativeSourceClockStageFamily n W i (RSPAttemptCipherCoins S κ L) bound)
    (growing : ∀ h : (W.tagged.get i).2 = true,
      NativeSourceClockStageFamily n W i
        (NativeSourceRetainedAdvice S κ L (mode ⟨nativeSourceAttemptRank W i.val,nativeSourceAttemptRank_lt_of_kept W i h⟩)) bound)
    (h : (W.tagged.get i).2 = true) :
    byOriginalKeep S κ L W mode i bound stationary growing =
      (growing h).withAdvice (cast (congrArg (NativeSourceAttemptAdvice S κ L) (nativeSourceAttemptMode_retained W mode i h))) := by
  unfold byOriginalKeep
  rw [dif_pos h]

end NativeSourceClockStageFamily

theorem nativeSourceAttemptAdvice_cast_average {A : Type*} [AddCommMonoid A] [SMul ℝ A]
    (S : QFHEScheme) (κ L : ℕ) (mode mode' : Option SourcePhysicalPhaseMode) (h : mode = mode')
    (f : NativeSourceAttemptAdvice S κ L mode' → A) :
    (∑ a : NativeSourceAttemptAdvice S κ L mode,
      nativeSourceAttemptAdviceWeight S κ L mode • f (cast (congrArg (NativeSourceAttemptAdvice S κ L) h) a)) =
      ∑ a : NativeSourceAttemptAdvice S κ L mode', nativeSourceAttemptAdviceWeight S κ L mode' • f a := by
  subst mode'
  rfl

end QSampVerif.HNTest.NativeLabel
