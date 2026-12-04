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

/-- The original two-round retained update at a fixed clock position,
including the reserved response after the prescribed physical mode. -/
noncomputable def nativeSourceClockModeHistory (P : Prover) (S : QFHEScheme) (κ L k i : ℕ)
    (anchor : ℕ → Fin 9) (axes : ℕ → SourceAxisRequest) (reference : Question 9) (decode : RSPFirstDecoder)
    (mode : SourcePhysicalPhaseMode) : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1) :=
  let first := nativeOriginalSourceStep P k i false
  let next := nativeOriginalSourceStep P k i true
  let choose := nativeWindowChoice reference decode anchor (fun j _ => axes j)
  (nativeSourceSecondKetStep k next (anchor k)).comp (nativeSourcePhysicalModeKet k S κ L first next (choose k) mode)

/-- Compare the two local representations while keeping the logged
call and the ket-history update fixed across the whole pure input. -/
def NativeSourceClockPureReplay {n out tape : ℕ} {W : RSPKeepWindows} {i : Fin W.tagged.length}
    {A : Type*} [Fintype A] (hOut : out = nativeSourceAttemptRank W (i.val+1))
    (K : NativeSourceKetHistory n (nativeSourceAttemptRank W i.val) →ₗ[ℝ] NativeSourceKetHistory n out)
    (run : A → NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W (i.val+1))) tape) (weight : ℝ) : Prop :=
  ∀ (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n (nativeSourceAttemptRank W i.val))),
    let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    cast (congrArg (NativeSourceLabelState n) hOut)
      (nativeSourceLabelKetDensity n out (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, weight • (run a).labelStep ρ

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

/-- An equal presentation of the same unchallenged raw-history update
intertwines with the fixed circuit clock on every live history. -/
theorem nativeSourceFixedClockOther_intertwine_of_eq {n bound out : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (cut : Fin W.tagged.length) (mode : Fin W.tagged.length → Option SourcePhysicalPhaseMode)
    (stage : ∀ i : {i : Fin W.tagged.length // i ≠ cut},
      NativeSourceClockStageFamily n W i.val (NativeSourceAttemptAdvice S κ L (mode i.val)) bound)
    (width : Fin W.tagged.length → ℕ)
    (hWidth : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, (stage i).width = width i.val)
    (chosen : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall
      (nativeSourceWidth n (nativeSourceAttemptRank W cut.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W (cut.val+1))) (width cut))
    (i : {i : Fin W.tagged.length // i ≠ cut}) (hOut : out = nativeSourceAttemptRank W (i.val.val+1))
    (K actual : NativeSourceKetHistory n (nativeSourceAttemptRank W i.val.val) →ₗ[ℝ] NativeSourceKetHistory n out)
    (hActual : actual = K) :
    let rank := nativeSourceAttemptRank W
    let other (j : {i : Fin W.tagged.length // i ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode j.val)) :=
      ((stage j).run a).withTapeWidth (hWidth j)
    let V (j : Fin W.tagged.length) := NativeSourceLabelState n (rank j.val) →ₗ[ℝ] NativeSourceLabelState n (rank (j.val+1))
    let call := nativeSourceChallengeAdviceCall (A := V) S κ L cut mode
      (fun a => (chosen a).labelStep) (fun j a => (other j a).labelStep)
    let clock (j : Fin W.tagged.length) := ∑ a, nativeSourceChallengeAdviceWeight S κ L cut mode j a • call j a
    NativeSourceClockPureReplay (i := i.val) hOut K (stage i).run (nativeSourceAttemptAdviceWeight S κ L (mode i.val)) →
    (nativeSourceLabelKetDensity n out).comp actual =
      (nativeSourceClockChannel (V := NativeSourceLabelState n) W clock i.val.val (rank i.val.val) out).comp
        (nativeSourceLabelKetDensity n (rank i.val.val)) := by
  intro rank other V call clock hPure
  have hReplay := nativeSourceClockChannel_intertwine_onPure W i.val hOut actual clock (by
    intro history ψ
    let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    have hAverage : clock i.val =
        ∑ a : NativeSourceAttemptAdvice S κ L (mode i.val), nativeSourceAttemptAdviceWeight S κ L (mode i.val) •
          ((stage i).run a).labelStep := nativeSourceFixedClockOther_average S κ L W cut mode stage width hWidth chosen i
    change _ = clock i.val ρ
    rw [hAverage,LinearMap.sum_apply]
    let y : NativeSourceKetHistory n (rank i.val.val) := Finsupp.single (history,ψ) 1
    let results (L : NativeSourceKetHistory n (rank i.val.val) →ₗ[ℝ] NativeSourceKetHistory n out) :=
      cast (congrArg (NativeSourceLabelState n) hOut) (nativeSourceLabelKetDensity n out (L y))
    have hTransfer := congrArg results hActual
    exact hTransfer.trans (by simpa only [LinearMap.smul_apply] using hPure history ψ))
  exact LinearMap.ext hReplay

/-- At an unchallenged position the original raw-history update and
the fixed circuit clock induce the same channel on every live history. -/
theorem nativeSourceFixedClockOther_intertwine {n bound out : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (cut : Fin W.tagged.length) (mode : Fin W.tagged.length → Option SourcePhysicalPhaseMode)
    (stage : ∀ i : {i : Fin W.tagged.length // i ≠ cut},
      NativeSourceClockStageFamily n W i.val (NativeSourceAttemptAdvice S κ L (mode i.val)) bound)
    (width : Fin W.tagged.length → ℕ)
    (hWidth : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, (stage i).width = width i.val)
    (chosen : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall
      (nativeSourceWidth n (nativeSourceAttemptRank W cut.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W (cut.val+1))) (width cut))
    (i : {i : Fin W.tagged.length // i ≠ cut}) (hOut : out = nativeSourceAttemptRank W (i.val.val+1))
    (K : NativeSourceKetHistory n (nativeSourceAttemptRank W i.val.val) →ₗ[ℝ] NativeSourceKetHistory n out) :
    let rank := nativeSourceAttemptRank W
    let other (j : {i : Fin W.tagged.length // i ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode j.val)) :=
      ((stage j).run a).withTapeWidth (hWidth j)
    let V (j : Fin W.tagged.length) := NativeSourceLabelState n (rank j.val) →ₗ[ℝ] NativeSourceLabelState n (rank (j.val+1))
    let call := nativeSourceChallengeAdviceCall (A := V) S κ L cut mode
      (fun a => (chosen a).labelStep) (fun j a => (other j a).labelStep)
    let clock (j : Fin W.tagged.length) := ∑ a, nativeSourceChallengeAdviceWeight S κ L cut mode j a • call j a
    (∀ (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n (rank i.val.val))),
      let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
      cast (congrArg (NativeSourceLabelState n) hOut)
        (nativeSourceLabelKetDensity n out (K (Finsupp.single (history,ψ) 1))) =
        ∑ a : NativeSourceAttemptAdvice S κ L (mode i.val), nativeSourceAttemptAdviceWeight S κ L (mode i.val) •
          ((stage i).run a).labelStep ρ) →
    ∀ x, nativeSourceLabelKetDensity n out (K x) =
      nativeSourceClockChannel (V := NativeSourceLabelState n) W clock i.val.val (rank i.val.val) out
        (nativeSourceLabelKetDensity n (rank i.val.val) x) := by
  intro rank other V call clock hPure x
  exact DFunLike.congr_fun (nativeSourceFixedClockOther_intertwine_of_eq S κ L W cut mode stage width hWidth chosen i hOut K K rfl hPure) x

end QSampVerif.HNTest.NativeLabel
