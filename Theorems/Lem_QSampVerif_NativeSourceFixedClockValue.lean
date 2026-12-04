import Theorems.Lem_QSampVerif_NativeSourceFixedClockRead
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity
import Theorems.Lem_QSampVerif_NativeSourceFixedAdviceComparison

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Passing to the local label channel commutes with updating the
same single native challenge circuit on its existing tape slot. -/
theorem nativeSourceClockLabel_update {N : ℕ} (live : ℕ → ℕ) (size : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (size i))
    (cut : Fin N) (U : NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (size cut)) :
    (fun i => (Function.update T cut U i).labelStep) = Function.update (fun i => (T i).labelStep) cut U.labelStep := by
  funext i
  by_cases hi : i = cut
  · subst i
    rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne hi,Function.update_of_ne hi]

/-- Fixing the original advice and running the native comparison
produces the same complete label observable as the averaged windows. -/
theorem nativeSourceFixedClockValue {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (keep : ℕ → Bool) (K N : ℕ) (ψ : QState n) :
    let W := rspSourceKeepWindows keep K N
    let rank := nativeSourceAttemptRank W
    let live j := nativeSourceWidth n (rank j)
    let V := NativeSourceLabelState n
    let initial : V 0 := Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))
    ∀ (cut : Fin W.tagged.length) (mode : Fin W.tagged.length → Option SourcePhysicalPhaseMode)
      (size : Fin W.tagged.length → ℕ)
      (chosen : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (size cut))
      (other : ∀ j : {j : Fin W.tagged.length // j ≠ cut}, NativeSourceAttemptAdvice S κ L (mode j.val) →
        NativeSourceLoggedCall (live j.val.val) (live (j.val.val+1)) (size j.val))
      (base : NativeSourceUnchallengedAdvice S κ L cut mode → ∀ i : Fin W.tagged.length,
        NativeSourceLoggedCall (live i.val) (live (i.val+1)) (size i))
      (effect : List (Qubits 9) → Matrix (Qubits n) (Qubits n) ℂ)
      (test : NativeSourceUnchallengedAdvice S κ L cut mode → ℝ),
      (∀ rest (j : {j : Fin W.tagged.length // j ≠ cut}), base rest j.val = other j (rest j)) →
      (∀ rest, test rest = ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L *
        nativeSourceLabelObservable n (rank W.tagged.length) effect
          (dependentChronologicalApply (fun j => V (rank j)) initial W.tagged.length
            (fun i => ((Function.update (base rest) cut (chosen cipher)) i).labelStep))) →
      let A (i : Fin W.tagged.length) := V (rank i.val) →ₗ[ℝ] V (rank (i.val+1))
      let call := nativeSourceChallengeAdviceCall (A := A) S κ L cut mode (fun a => (chosen a).labelStep) (fun j a => (other j a).labelStep)
      let average (i : Fin W.tagged.length) := ∑ a, nativeSourceChallengeAdviceWeight S κ L cut mode i a • call i a
      let U (k j : ℕ) := nativeSourceClockChannel (V := V) W average j k k
      let R (k j : ℕ) := nativeSourceClockChannel (V := V) W average j k (k+1)
      nativeSourceLabelObservable n W.before.length effect (nativeAttemptWindow (U W.before.length) W.after
        (dependentChronologicalApply V initial W.before.length (fun i =>
          (R i.val (W.before.get i).2).comp (nativeAttemptWindow (U i.val) (W.before.get i).1)))) =
        ∑ rest : NativeSourceUnchallengedAdvice S κ L cut mode,
          nativeSourceUnchallengedAdviceWeight S κ L cut mode * test rest := by
  intro W rank live V initial cut mode size chosen other base effect test hBase hTest A call average U R
  let choose a := (chosen a).labelStep
  let side (j : {j : Fin W.tagged.length // j ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode j.val)) := (other j a).labelStep
  let stage (rest : NativeSourceUnchallengedAdvice S κ L cut mode) (i : Fin W.tagged.length) := (base rest i).labelStep
  let read := nativeSourceLabelObservable n W.before.length effect
  have hStage (rest : NativeSourceUnchallengedAdvice S κ L cut mode) (i : {j : Fin W.tagged.length // j ≠ cut}) :
      stage rest i.val = side i (rest i) := congrArg NativeSourceLoggedCall.labelStep (hBase rest i)
  have hRead := nativeSourceFixedClockRead (V := V) S κ L keep K N initial cut mode choose side read stage hStage
  refine hRead.trans (Finset.sum_congr rfl fun rest _ => congrArg (nativeSourceUnchallengedAdviceWeight S κ L cut mode * ·) ?_)
  refine (Finset.sum_congr rfl fun cipher _ => congrArg (nativeSourceCipherWeight S κ L * ·) ?_).trans (hTest rest).symm
  let res (C : ∀ i : Fin W.tagged.length, V (rank i.val) →ₗ[ℝ] V (rank (i.val+1))) :=
    dependentChronologicalApply (fun j => V (rank j)) initial W.tagged.length C
  let updated := Function.update (stage rest) cut (choose cipher)
  let B := fun i => ((Function.update (base rest) cut (chosen cipher)) i).labelStep
  have hMap : B = updated := nativeSourceClockLabel_update live size (base rest) cut (chosen cipher)
  exact (nativeSourceLabelObservable_cast (nativeSourceAttemptRank_final W) effect (res updated)).trans
    (congrArg (fun C => nativeSourceLabelObservable n (rank W.tagged.length) effect (res C)) hMap.symm)

end QSampVerif.HNTest.NativeLabel
