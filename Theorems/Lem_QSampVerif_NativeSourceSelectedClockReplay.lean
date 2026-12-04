import Theorems.Lem_QSampVerif_NativeSourceSelectedClockDensity
import Theorems.Lem_QSampVerif_NativeSourceClockCallAverage

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

private theorem sourceSelectedClock_output {m out tape : ℕ} (first next : RoundStep m) (msg : Str)
    (anchor : Fin 9) (word : Layered (regularTagWidth m)) (work : ℕ)
    (hOut : regularTagWidth m = out)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape) :
    nativeSourceSelectedClockCall first next msg anchor word work hOut hTape =
      (nativeSourceSelectedClockCall first next msg anchor word work rfl hTape).withOutputWidth hOut := by
  subst out
  rfl

/-- The chosen slot's averaged native channel executes the literal
signed word and reserved reply on every original quantum history. -/
theorem nativeSourceSelectedClockAt_intertwine {n tape : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (i : Fin W.tagged.length) (hTag : (W.tagged.get i).2 = true)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank W i.val)))
    (anchor : Fin 9) (axes : SourceAxisRequest) (word : PublicSourceResidualWord) (q : Question 9) (work : ℕ)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape)
    (clock : ∀ j : Fin W.tagged.length, NativeSourceLabelState n (nativeSourceAttemptRank W j.val) →ₗ[ℝ]
      NativeSourceLabelState n (nativeSourceAttemptRank W (j.val+1))) :
    let k := nativeSourceAttemptRank W i.val
    let m := nativeSourceWidth n k
    let hOut : k+1 = nativeSourceAttemptRank W (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,hTag]
      rfl
    let T (a : RSPAttemptCipherCoins S κ L) := nativeSourceSelectedClockCall first next
      (nativeSourceSelectedMessage S κ L q a) anchor (word.circuit m axes) work (congrArg (nativeSourceWidth n) hOut) hTape
    let K := (nativeSourceSecondKetStep k next anchor).comp (nativeSourceWordKetStep k S κ L first next anchor axes word q)
    clock i = ∑ a, nativeSourceCipherWeight S κ L • (T a).labelStep →
    ∀ x, nativeSourceLabelKetDensity n (k+1) (K x) =
      nativeSourceClockChannel (V := NativeSourceLabelState n) W clock i.val k (k+1) (nativeSourceLabelKetDensity n k x) := by
  intro k m hOut T K hClock x
  let weight := fun _ : RSPAttemptCipherCoins S κ L => nativeSourceCipherWeight S κ L
  let U (a : RSPAttemptCipherCoins S κ L) := nativeSourceSelectedClockCall first next
    (nativeSourceSelectedMessage S κ L q a) anchor (word.circuit m axes) work rfl hTape
  let hLive := congrArg (nativeSourceWidth n) hOut
  have hStage (a : RSPAttemptCipherCoins S κ L) : T a = (U a).withOutputWidth hLive :=
    sourceSelectedClock_output first next _ anchor _ work hLive hTape
  have hLocal : clock i = ∑ a, weight a • ((U a).withOutputWidth hLive).labelStep :=
    hClock.trans (Finset.sum_congr rfl fun a _ => congrArg (fun C => weight a • C.labelStep) (hStage a))
  have hAverage := nativeSourceClockChannel_callAverage W i (k+1) hOut U weight clock hLocal
  have hReplay := nativeSourceClockLabel_step K (fun _ : RSPAttemptCipherCoins S κ L => tape) U weight (by
    intro history ψ
    exact nativeSourceSelectedClockCall_labelPaths (n := n) (tape := tape) k S κ L first next anchor q axes word work hTape history ψ) x
  exact hReplay.trans (congrArg (fun C => C (nativeSourceLabelKetDensity n k x)) hAverage.symm)

end QSampVerif.HNTest.NativeLabel
