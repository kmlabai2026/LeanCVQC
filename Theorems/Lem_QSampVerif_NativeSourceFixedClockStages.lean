import Theorems.Lem_QSampVerif_NativeSourceClockChallengeExperiment
import Theorems.Lem_QSampVerif_NativeSourceChallengeAdviceCall
import Theorems.Lem_QSampVerif_NativeSourceSelectedClockDensity

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- A family of original source stage circuits with one advice type
and one allocated local tape. Both its actual gates and its physical
flag count are accounted for at the stage. -/
structure NativeSourceClockStageFamily (n : ℕ) (W : RSPKeepWindows) (i : Fin W.tagged.length)
    (Advice : Type*) (gateLimit : ℕ) where
  width : ℕ
  run : Advice → NativeSourceLoggedCall
    (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
    (nativeSourceWidth n (nativeSourceAttemptRank W (i.val+1))) width
  input_chart : ∀ a, (run a).call.input.trans (nativeSourceAttemptChart n W (i.val+1)) = nativeSourceAttemptChart n W i.val
  gates_le : ∀ a, numInstr (run a).call.circuit ≤ gateLimit
  tests_le : ∀ a, (run a).tests.length ≤ 2

private theorem nativeSourceSelectedStage_input {n : ℕ} (W : RSPKeepWindows) (cut : Fin W.tagged.length)
    (hTag : (W.tagged.get cut).2 = true)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank W cut.val)))
    (anchor : Fin 9) (work tape : ℕ)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape) :
    let rank := nativeSourceAttemptRank W
    let hOut : regularTagWidth (nativeSourceWidth n (rank cut.val)) = nativeSourceWidth n (rank (cut.val+1)) :=
      congrArg (nativeSourceWidth n) (show rank cut.val+1 = rank (cut.val+1) by
        unfold rank
        rw [nativeSourceAttemptRank_succ,hTag]
        rfl)
    let T := nativeSourceSelectedClockCall first next [] anchor [] work hOut hTape
    T.call.input.trans (nativeSourceAttemptChart n W (cut.val+1)) = nativeSourceAttemptChart n W cut.val := by
  intro rank hOut T
  let L := nativeSourceRetainedWordLoggedCall first next [] anchor [] work
  have hInput : L.call.input = regularTagInputWire _ := rfl
  have hTapeInput := ((L.withOutputWidth hOut).withTapeWidth_static hTape).2.1
  change T.call.input = (L.withOutputWidth hOut).call.input at hTapeInput
  rw [hTapeInput]
  exact nativeSourceAttemptLogged_growing W cut hTag L hInput

/-- Assemble the actual fixed comparison clock with the selected cut
and every other source stage in its own original position. -/
theorem nativeSourceFixedClockStages {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (cut : Fin W.tagged.length) (hTag : (W.tagged.get cut).2 = true)
    (mode : Fin W.tagged.length → Option SourcePhysicalPhaseMode) (bound : ℕ)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank W cut.val)))
    (anchor : Fin 9) (work : ℕ)
    (other : ∀ i : {i : Fin W.tagged.length // i ≠ cut},
      NativeSourceClockStageFamily n W i.val (NativeSourceAttemptAdvice S κ L (mode i.val)) bound)
    (hCutSize : numInstr (nativeSourceRetainedWordLoggedCall first next [] anchor [] work).call.circuit ≤ bound) :
    let rank := nativeSourceAttemptRank W
    let live j := nativeSourceWidth n (rank j)
    let oldWidth := nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work
    let width (i : Fin W.tagged.length) := if hi : i = cut then oldWidth else (other ⟨i,hi⟩).width
    let hOut : regularTagWidth (live cut.val) = live (cut.val+1) :=
      congrArg (nativeSourceWidth n) (show rank cut.val+1 = rank (cut.val+1) by
        unfold rank
        rw [nativeSourceAttemptRank_succ,hTag]
        rfl)
    let hTape : oldWidth = width cut := by simp only [width,dif_pos (show cut = cut from rfl)]
    let base := nativeSourceSelectedClockCall first next [] anchor [] work hOut hTape
    let tail (i : {i : Fin W.tagged.length // i ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode i.val)) :
        NativeSourceLoggedCall (live i.val.val) (live (i.val.val+1)) (width i.val) :=
      ((other i).run a).withTapeWidth (by unfold width; rw [dif_neg i.property])
    let T (rest : NativeSourceUnchallengedAdvice S κ L cut mode) :
        ∀ i : Fin W.tagged.length, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i) :=
      nativeSourceChallengeAdviceBase S κ L cut mode base tail rest
    (∀ rest, T rest cut = base) ∧
    (∀ rest (i : {i : Fin W.tagged.length // i ≠ cut}), T rest i.val = tail i (rest i)) ∧
    (∀ rest i, ((T rest i).call.input).trans (nativeSourceAttemptChart n W (i.val+1)) = nativeSourceAttemptChart n W i.val) ∧
    (∀ rest i, numInstr (T rest i).call.circuit ≤ bound) ∧
    ∀ rest i, (T rest i).tests.length ≤ 2 := by
  intro rank live oldWidth width hOut hTape base tail T
  let A (i : Fin W.tagged.length) := NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i)
  have hBase (rest : NativeSourceUnchallengedAdvice S κ L cut mode) :
      T rest cut = base ∧ ∀ i : {i : Fin W.tagged.length // i ≠ cut}, T rest i.val = tail i (rest i) :=
    nativeSourceChallengeAdviceBase_spec (A := A) S κ L cut mode base tail rest
  have hStatic (i : {i : Fin W.tagged.length // i ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode i.val)) :=
    ((other i).run a).withTapeWidth_static (show (other i).width = width i.val by unfold width; rw [dif_neg i.property])
  refine ⟨fun rest => (hBase rest).1,fun rest => (hBase rest).2,?_,?_,?_⟩
  · intro rest i
    by_cases hi : i = cut
    · subst i
      rw [(hBase rest).1]
      exact nativeSourceSelectedStage_input W cut hTag first next anchor work (width cut) hTape
    · let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hi⟩
      rw [(hBase rest).2 j]
      have hEq : (tail j (rest j)).call.input = ((other j).run (rest j)).call.input := (hStatic j (rest j)).2.1
      rw [hEq]
      exact (other j).input_chart (rest j)
  · intro rest i
    by_cases hi : i = cut
    · subst i
      rw [(hBase rest).1]
      change numInstr (((nativeSourceRetainedWordLoggedCall first next [] anchor [] work).withOutputWidth hOut).withTapeWidth
        hTape).call.circuit ≤ bound
      rwa [NativeSourceLoggedCall.withTapeWidth_numInstr,NativeSourceLoggedCall.withOutputWidth_numInstr]
    · let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hi⟩
      rw [(hBase rest).2 j]
      exact (NativeSourceLoggedCall.withTapeWidth_numInstr ((other j).run (rest j)) _).le.trans
        ((other j).gates_le (rest j))
  · intro rest i
    by_cases hi : i = cut
    · subst i
      rw [(hBase rest).1]
      unfold base nativeSourceSelectedClockCall
      rw [((nativeSourceRetainedWordLoggedCall first next [] anchor [] work).withOutputWidth hOut).withTapeWidth_static hTape |>.2.2.2,
        List.length_map,NativeSourceLoggedCall.withOutputWidth_tests]
      exact Nat.zero_le 2
    · let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hi⟩
      rw [(hBase rest).2 j]
      have hLen : (tail j (rest j)).tests.length = ((other j).run (rest j)).tests.length :=
        (congrArg List.length (hStatic j (rest j)).2.2.2).trans (List.length_map _)
      exact hLen.le.trans ((other j).tests_le (rest j))

end QSampVerif.HNTest.NativeLabel
