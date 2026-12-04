import Theorems.Lem_QSampVerif_NativeSourceTapeOriginalSchedule
import Theorems.Lem_QSampVerif_NativeSourceLoggedCall

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

namespace NativeSourceLoggedCall

/-- A source call with the same physical output width can be entered
in the literal clock array at its exact next rank. -/
def withOutputWidth {n m m' tape : ℕ} (T : NativeSourceLoggedCall n m tape) (e : m = m') :
    NativeSourceLoggedCall n m' tape := e ▸ T

theorem withOutputWidth_input {n m m' tape : ℕ} (T : NativeSourceLoggedCall n m tape) (e : m = m') :
    (T.withOutputWidth e).call.input = T.call.input.trans (finCongr e).toEmbedding := by
  subst m'
  rfl

theorem withOutputWidth_seed {n m m' tape : ℕ} (T : NativeSourceLoggedCall n m tape) (e : m = m') :
    (T.withOutputWidth e).call.seed = T.call.seed := by
  subst m'
  rfl

theorem withOutputWidth_ports {n m m' tape : ℕ} (T : NativeSourceLoggedCall n m tape) (e : m = m') :
    (T.withOutputWidth e).ports = T.ports := by
  subst m'
  rfl

theorem withOutputWidth_tests {n m m' tape : ℕ} (T : NativeSourceLoggedCall n m tape) (e : m = m') :
    (T.withOutputWidth e).tests = T.tests := by
  subst m'
  rfl

/-- The cast only identifies equal output widths. It preserves the
actual native gates, report guard and protected update after placement. -/
theorem withOutputWidth_placed {n m m' final tape total : ℕ} (T : NativeSourceLoggedCall n m tape)
    (e : m = m') (chart : Fin m' ↪ Fin final) (slot : Fin tape ↪ Fin total) :
    (T.withOutputWidth e).call.placed chart slot = T.call.placed ((finCongr e).toEmbedding.trans chart) slot := by
  subst m'
  rfl

end NativeSourceLoggedCall

/-- An original stationary attempt takes the same live chart into
the next clock slot. Its workspace, raw reports, and vote stay on its
allocated tape. -/
theorem nativeSourceAttemptLogged_stationary {n tape : ℕ} (windows : RSPKeepWindows)
    (i : Fin windows.tagged.length) (h : (windows.tagged.get i).2 = false)
    (T : NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank windows i.val))
      (nativeSourceWidth n (nativeSourceAttemptRank windows i.val)) tape)
    (hInput : T.call.input = Function.Embedding.refl _) :
    let hRank : nativeSourceAttemptRank windows i.val = nativeSourceAttemptRank windows (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    let U := T.withOutputWidth (congrArg (nativeSourceWidth n) hRank)
    U.call.input.trans (nativeSourceAttemptChart n windows (i.val+1)) =
      nativeSourceAttemptChart n windows i.val := by
  intro hRank U
  change (T.withOutputWidth _).call.input.trans _ = _
  rw [NativeSourceLoggedCall.withOutputWidth_input,hInput,Function.Embedding.refl_trans]
  exact nativeSourceAttemptChart_stationary n windows i h

/-- An original retained attempt grows the same live chart by the
native tag register, at its own selected clock slot. -/
theorem nativeSourceAttemptLogged_growing {n tape : ℕ} (windows : RSPKeepWindows)
    (i : Fin windows.tagged.length) (h : (windows.tagged.get i).2 = true)
    (T : NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank windows i.val))
      (regularTagWidth (nativeSourceWidth n (nativeSourceAttemptRank windows i.val))) tape)
    (hInput : T.call.input = regularTagInputWire _) :
    let hRank : nativeSourceAttemptRank windows i.val+1 = nativeSourceAttemptRank windows (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    let U := T.withOutputWidth (congrArg (nativeSourceWidth n) hRank)
    U.call.input.trans (nativeSourceAttemptChart n windows (i.val+1)) =
      nativeSourceAttemptChart n windows i.val := by
  intro hRank U
  change (T.withOutputWidth _).call.input.trans _ = _
  rw [NativeSourceLoggedCall.withOutputWidth_input,hInput]
  exact nativeSourceAttemptChart_growing n windows i h

end QSampVerif.HNTest.NativeLabel
