import Theorems.Lem_QSampVerif_NativeSourceFixedClockStages

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

namespace NativeSourceLoggedCall

/-- An output-rank identification preserves the complete typed report. -/
def withOutputWidth_report {n m m' tape : ℕ} (T : NativeSourceLoggedCall n m tape) (h : m = m') :
    T.call.Report ≃ (T.withOutputWidth h).call.Report := by
  subst m'
  exact Equiv.refl _

theorem withOutputWidth_report_label {n m m' tape : ℕ} (T : NativeSourceLoggedCall n m tape) (h : m = m')
    (r : T.call.Report) :
    (T.withOutputWidth h).label ((T.withOutputWidth h).call.record (T.withOutputWidth_report h r)) =
      T.label (T.call.record r) := by
  subst m'
  rfl

def withTapeWidth_report {n m tape tape' : ℕ} (T : NativeSourceLoggedCall n m tape) (h : tape = tape') :
    T.call.Report ≃ (T.withTapeWidth h).call.Report := by
  subst tape'
  exact Equiv.refl _

theorem withTapeWidth_report_label {n m tape tape' : ℕ} (T : NativeSourceLoggedCall n m tape) (h : tape = tape')
    (r : T.call.Report) :
    (T.withTapeWidth h).label ((T.withTapeWidth h).call.record (T.withTapeWidth_report h r)) =
      T.label (T.call.record r) := by
  subst tape'
  rfl

end NativeSourceLoggedCall

namespace NativeSourceClockStageFamily

/-- The original test or surplus call preserves the live chart. Its
exact local report can still be read after moving to the clock rank. -/
def stationary {n tape : ℕ} {A : Type*} (W : RSPKeepWindows) (i : Fin W.tagged.length)
    (hFlag : (W.tagged.get i).2 = false) (bound : ℕ)
    (T : A → NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W i.val)) tape)
    (hInput : ∀ a, (T a).call.input = Function.Embedding.refl _)
    (hGate : ∀ a, numInstr (T a).call.circuit ≤ bound) (hGuard : ∀ a, (T a).tests.length ≤ 2) :
    NativeSourceClockStageFamily n W i A bound := by
  let rank := nativeSourceAttemptRank W
  have hRank : rank i.val = rank (i.val+1) := by
    unfold rank
    rw [nativeSourceAttemptRank_succ,hFlag]
    rfl
  let hLive := congrArg (nativeSourceWidth n) hRank
  refine ⟨tape,fun a => (T a).withOutputWidth hLive,?_,?_,?_⟩
  · intro a
    exact nativeSourceAttemptLogged_stationary W i hFlag (T a) (hInput a)
  · intro a
    exact (NativeSourceLoggedCall.withOutputWidth_numInstr (T a) hLive).le.trans (hGate a)
  · intro a
    exact (congrArg List.length (NativeSourceLoggedCall.withOutputWidth_tests (T a) hLive)).le.trans (hGuard a)

/-- Every native retained stage grows the same live chart by one
source register and keeps its own guard and raw report. -/
def growing {n tape : ℕ} {A : Type*} (W : RSPKeepWindows) (i : Fin W.tagged.length)
    (hFlag : (W.tagged.get i).2 = true) (bound : ℕ)
    (T : A → NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
      (regularTagWidth (nativeSourceWidth n (nativeSourceAttemptRank W i.val))) tape)
    (hInput : ∀ a, (T a).call.input = regularTagInputWire _)
    (hGate : ∀ a, numInstr (T a).call.circuit ≤ bound) (hGuard : ∀ a, (T a).tests.length ≤ 2) :
    NativeSourceClockStageFamily n W i A bound := by
  let rank := nativeSourceAttemptRank W
  have hRank : rank i.val+1 = rank (i.val+1) := by
    unfold rank
    rw [nativeSourceAttemptRank_succ,hFlag]
    rfl
  let hLive := congrArg (nativeSourceWidth n) hRank
  refine ⟨tape,fun a => (T a).withOutputWidth hLive,?_,?_,?_⟩
  · intro a
    exact nativeSourceAttemptLogged_growing W i hFlag (T a) (hInput a)
  · intro a
    exact (NativeSourceLoggedCall.withOutputWidth_numInstr (T a) hLive).le.trans (hGate a)
  · intro a
    exact (congrArg List.length (NativeSourceLoggedCall.withOutputWidth_tests (T a) hLive)).le.trans (hGuard a)

end NativeSourceClockStageFamily

end QSampVerif.HNTest.NativeLabel
