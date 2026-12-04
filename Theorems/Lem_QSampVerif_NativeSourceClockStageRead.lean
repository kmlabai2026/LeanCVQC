import Theorems.Lem_QSampVerif_NativeSourceClockStageMode
import Theorems.Lem_QSampVerif_NativeSourceClockPointReplay
import Theorems.Lem_QSampVerif_NativeSourceClockCallAverage

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

namespace NativeSourceClockStageFamily

/-- The fixed original keep flag transports the same locally averaged
stationary stage even when the physical mode of each retained slot varies. -/
theorem byOriginalKeep_stationary_average {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (W : RSPKeepWindows) (mode : Fin W.before.length → SourcePhysicalPhaseMode) (i : Fin W.tagged.length) (bound : ℕ)
    (stationary : (W.tagged.get i).2 = false →
      NativeSourceClockStageFamily n W i (RSPAttemptCipherCoins S κ L) bound)
    (growing : ∀ h : (W.tagged.get i).2 = true,
      NativeSourceClockStageFamily n W i
        (NativeSourceRetainedAdvice S κ L (mode ⟨nativeSourceAttemptRank W i.val,nativeSourceAttemptRank_lt_of_kept W i h⟩)) bound)
    (h : (W.tagged.get i).2 = false) :
    let m := nativeSourceAttemptMode W mode i
    let stage := byOriginalKeep S κ L W mode i bound stationary growing
    (∑ a : NativeSourceAttemptAdvice S κ L m, nativeSourceAttemptAdviceWeight S κ L m • (stage.run a).labelStep) =
      ∑ a : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L • ((stationary h).run a).labelStep := by
  intro m stage
  let hMode : m = none := nativeSourceAttemptMode_stationary W mode i h
  let e := cast (congrArg (NativeSourceAttemptAdvice S κ L) hMode)
  have hStage : stage = (stationary h).withAdvice e := byOriginalKeep_stationary S κ L W mode i bound stationary growing h
  rw [hStage]
  exact nativeSourceAttemptAdvice_cast_average S κ L m none hMode (fun a => ((stationary h).run a).labelStep)

/-- The fixed original keep flag transports the locally averaged growing
stage with exactly the prescribed retained mode's private advice. -/
theorem byOriginalKeep_growing_average {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (W : RSPKeepWindows) (mode : Fin W.before.length → SourcePhysicalPhaseMode) (i : Fin W.tagged.length) (bound : ℕ)
    (stationary : (W.tagged.get i).2 = false →
      NativeSourceClockStageFamily n W i (RSPAttemptCipherCoins S κ L) bound)
    (growing : ∀ h : (W.tagged.get i).2 = true,
      NativeSourceClockStageFamily n W i
        (NativeSourceRetainedAdvice S κ L (mode ⟨nativeSourceAttemptRank W i.val,nativeSourceAttemptRank_lt_of_kept W i h⟩)) bound)
    (h : (W.tagged.get i).2 = true) :
    let m := nativeSourceAttemptMode W mode i
    let b := mode ⟨nativeSourceAttemptRank W i.val,nativeSourceAttemptRank_lt_of_kept W i h⟩
    let stage := byOriginalKeep S κ L W mode i bound stationary growing
    (∑ a : NativeSourceAttemptAdvice S κ L m, nativeSourceAttemptAdviceWeight S κ L m • (stage.run a).labelStep) =
      ∑ a : NativeSourceRetainedAdvice S κ L b, nativeSourceRetainedAdviceWeight S κ L b • ((growing h).run a).labelStep := by
  intro m b stage
  let hMode : m = some b := nativeSourceAttemptMode_retained W mode i h
  let e := cast (congrArg (NativeSourceAttemptAdvice S κ L) hMode)
  have hStage : stage = (growing h).withAdvice e := byOriginalKeep_growing S κ L W mode i bound stationary growing h
  rw [hStage]
  exact nativeSourceAttemptAdvice_cast_average S κ L m (some b) hMode (fun a => ((growing h).run a).labelStep)

end NativeSourceClockStageFamily

/-- Fixing a selected ciphertext location preserves every other compiled
stage's average when its call is indexed by the combined tape. -/
theorem nativeSourceFixedClockOther_average {n bound : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (cut : Fin W.tagged.length) (mode : Fin W.tagged.length → Option SourcePhysicalPhaseMode)
    (stage : ∀ i : {i : Fin W.tagged.length // i ≠ cut},
      NativeSourceClockStageFamily n W i.val (NativeSourceAttemptAdvice S κ L (mode i.val)) bound)
    (width : Fin W.tagged.length → ℕ)
    (hWidth : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, (stage i).width = width i.val)
    (chosen : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall
      (nativeSourceWidth n (nativeSourceAttemptRank W cut.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W (cut.val+1))) (width cut))
    (i : {i : Fin W.tagged.length // i ≠ cut}) :
    let other (j : {i : Fin W.tagged.length // i ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode j.val)) :=
      ((stage j).run a).withTapeWidth (hWidth j)
    let V (j : Fin W.tagged.length) := NativeSourceLabelState n (nativeSourceAttemptRank W j.val) →ₗ[ℝ]
      NativeSourceLabelState n (nativeSourceAttemptRank W (j.val+1))
    let call := nativeSourceChallengeAdviceCall (A := V) S κ L cut mode
      (fun a => (chosen a).labelStep) (fun j a => (other j a).labelStep)
    (∑ a, nativeSourceChallengeAdviceWeight S κ L cut mode i.val a • call i.val a) =
      ∑ a : NativeSourceAttemptAdvice S κ L (mode i.val), nativeSourceAttemptAdviceWeight S κ L (mode i.val) •
        ((stage i).run a).labelStep := by
  intro other V call
  refine (nativeSourceChallengeAdviceCall_other_average (A := V) S κ L cut mode (fun a => (chosen a).labelStep)
    (fun j a => (other j a).labelStep) i).trans (Finset.sum_congr rfl fun a _ => ?_)
  exact congrArg (nativeSourceAttemptAdviceWeight S κ L (mode i.val) • ·)
    (((stage i).run a).withTapeWidth_labelStep (hWidth i))

end QSampVerif.HNTest.NativeLabel
