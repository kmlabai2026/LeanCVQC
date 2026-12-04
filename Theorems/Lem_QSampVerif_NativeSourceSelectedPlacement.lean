import Theorems.Lem_QSampVerif_NativeSourceLoggedPlacement
import Theorems.Lem_QSampVerif_NativeSourceOrdinaryLoggedCalls

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The selected word of the comparator occupies the actual retained
tag slice and both original raw response slices at the source clock. -/
theorem nativeSourceSelectedWord_clockPlacement (n : ℕ) (windows : RSPKeepWindows)
    (i : Fin windows.tagged.length) (h : (windows.tagged.get i).2 = true)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank windows i.val)))
    (msg : Str) (anchor : Fin 9) (word : Layered (regularTagWidth (nativeSourceWidth n (nativeSourceAttemptRank windows i.val))))
    (work total : ℕ) :
    let hRank : nativeSourceAttemptRank windows i.val+1 = nativeSourceAttemptRank windows (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let T := nativeSourceRetainedWordLoggedCall first next msg anchor word work
    let U := T.withOutputWidth (congrArg (nativeSourceWidth n) hRank)
    let finalChart := nativeSourceAttemptChart n windows (i.val+1)
    let chart := (finCongr (congrArg (nativeSourceWidth n) hRank)).toEmbedding.trans finalChart
    ∀ slot : Fin (nativeSourceAttemptTapeWidth r s work) ↪ Fin total,
      (U.call.placed finalChart slot).circuit =
        Steane.embedCircuit (sourceTapeChartPlacement chart total)
          (nativeSourceTapeFixedRetainedWord first next msg anchor word
            ((nativeSourceAttemptFirstRaw r s work).trans slot) ((nativeSourceAttemptAnswer r s work).trans slot)
            ((nativeSourceAttemptSecondRaw r s work).trans slot)) := by
  intro hRank r s T U finalChart chart slot
  change ((T.withOutputWidth _).call.placed finalChart slot).circuit = _
  rw [NativeSourceLoggedCall.withOutputWidth_placed]
  exact nativeSourceRetainedWordLoggedCall_placed first next msg anchor word work chart slot

end QSampVerif.HNTest.NativeLabel
