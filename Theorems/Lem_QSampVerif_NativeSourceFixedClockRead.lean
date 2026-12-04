import Theorems.Lem_QSampVerif_NativeSourceWindowClockMaps
import Theorems.Lem_QSampVerif_NativeSourceChallengeAdviceCall

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Integrate the original finite advice independently at each
position, then fix the rest of the private tape and update exactly
the selected challenge slot. -/
theorem nativeSourceFixedClockRead {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (S : QFHEScheme) (κ L : ℕ) (choose : ℕ → Bool) (K N : ℕ) (init : V 0) :
    let W := rspSourceKeepWindows choose K N
    let rank := nativeSourceAttemptRank W
    let state := fun j => V (rank j)
    let A := fun i : Fin W.tagged.length => state i.val →ₗ[ℝ] state (i.val+1)
    ∀ (cut : Fin W.tagged.length) (mode : Fin W.tagged.length → Option SourcePhysicalPhaseMode)
      (chosen : RSPAttemptCipherCoins S κ L → A cut)
      (other : ∀ j : {j : Fin W.tagged.length // j ≠ cut}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
      (observe : V W.before.length →ₗ[ℝ] ℝ)
      (base : NativeSourceUnchallengedAdvice S κ L cut mode → ∀ i, A i),
      (∀ rest (j : {j : Fin W.tagged.length // j ≠ cut}), base rest j.val = other j (rest j)) →
      let call := nativeSourceChallengeAdviceCall S κ L cut mode chosen other
      let average (i : Fin W.tagged.length) := ∑ a, nativeSourceChallengeAdviceWeight S κ L cut mode i a • call i a
      let U (k j : ℕ) := nativeSourceClockChannel W average j k k
      let R (k j : ℕ) := nativeSourceClockChannel W average j k (k+1)
      observe (nativeAttemptWindow (U W.before.length) W.after
        (dependentChronologicalApply V init W.before.length (fun i =>
          (R i.val (W.before.get i).2).comp (nativeAttemptWindow (U i.val) (W.before.get i).1)))) =
        ∑ rest : NativeSourceUnchallengedAdvice S κ L cut mode,
          nativeSourceUnchallengedAdviceWeight S κ L cut mode *
            ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L *
              observe (cast (congrArg V (nativeSourceAttemptRank_final W))
                (dependentChronologicalApply state init W.tagged.length (Function.update (base rest) cut (chosen cipher)))) := by
  intro W rank state A cut mode chosen other observe base hBase call average U R
  refine (nativeSourceClockChallenge_read S κ L choose K N init cut mode call observe).trans ?_
  refine Finset.sum_congr rfl fun rest _ => congrArg (nativeSourceUnchallengedAdviceWeight S κ L cut mode * ·) ?_
  refine Finset.sum_congr rfl fun cipher _ => congrArg (nativeSourceCipherWeight S κ L * ·) ?_
  let finish (T : ∀ i, A i) :=
    observe (cast (congrArg V (nativeSourceAttemptRank_final W)) (dependentChronologicalApply state init W.tagged.length T))
  exact congrArg finish (nativeSourceChallengeAdviceCall_update S κ L cut mode chosen other rest cipher (base rest) (hBase rest))

end QSampVerif.HNTest.NativeLabel
